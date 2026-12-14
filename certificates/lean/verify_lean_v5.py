#!/usr/bin/env python3
"""Reproducibly build and axiom-audit the v5 Tier-I Lean certificates.

Run from any directory:
  python3 certificates/lean/verify_lean_v5.py
  python3 certificates/lean/verify_lean_v5.py --logs /absolute/path/run

Requires Lean/Lake v4.36.0-rc2 and the matching clean nine-package mirror
(default $HOME/lean/physics/.lake/packages). The runner creates a temporary,
source-clean Lake workspace, copies exact Git revisions without changing the
mirror, builds each module with warnings as errors, and runs one declaration
inventory plus a `#print axioms` query per public theorem/definition.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, subprocess, sys, tempfile, time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = ("SingleLightConeV41Cert", "GoldstoneMatching", "FiniteRecord", "JTAether", "TT15", "Trilemma")
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc2"
LEAN_COMMIT = "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"
LOCKS = {"lean-toolchain":"11c697aebe5b539d74f5069e497a588e7dfab1c4eeb74313f28357e351c55ca3",
 "lakefile.toml":"6ab879043ff10c564ba675ace9819a9f6cf62577ca3192598d24676187af97d0",
 "lake-manifest.json":"e077b26e64a5e72cc99c9cc80d66c4e3f32291f2214e9c5c0a4d20c5ab15d8ce"}
ALLOWED={"propext","Classical.choice","Quot.sound"}
DECL=re.compile(r"^certificate-declaration (theorem|definition) ([A-Za-z_][A-Za-z0-9_'.]*)$")
AXIOM=re.compile(r"^'([A-Za-z_][A-Za-z0-9_'.]*)' (?:does not depend on any axioms|depends on axioms: \[((?:[A-Za-z_][A-Za-z0-9_'.]*)(?:,\s*[A-Za-z_][A-Za-z0-9_'.]*)*)\])$")
def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def utc(): return datetime.now(timezone.utc).isoformat(timespec="seconds")
def command(argv, cwd, env, log, basename, report):
    start=time.monotonic(); proc=subprocess.run(argv,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    entry = {"argv": argv, "cwd": str(cwd), "exit_code": proc.returncode,
             "seconds": round(time.monotonic() - start, 3), "output": proc.stdout}
    if log is not None:
        path = log / basename
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(proc.stdout, encoding="utf-8")
        entry["log"] = str(path)
    report["commands"].append(entry)
    print(f"{argv!r}: exit {proc.returncode}", flush=True)
    require(proc.returncode == 0, f"command failed:\n{proc.stdout[-4000:]}")
    return proc.stdout
def scratch_dir():
    path = Path.home() / ".hermes" / "cache" / "scratch"
    return path if path.is_dir() else None

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packages-dir",type=Path,default=Path.home()/"lean/physics/.lake/packages")
    ap.add_argument("--logs",type=Path,help="external report and logs directory")
    ap.add_argument("--from-source", action="store_true", help="skip Mathlib cache; build dependencies from source")
    args=ap.parse_args();packages=args.packages_dir.expanduser().resolve()
    out = (args.logs.expanduser().resolve() if args.logs else HERE.parent.parent / "data")
    report={"schema_version":1,"status":"FAIL","started_utc":utc(),"toolchain":TOOLCHAIN,"expected_lean_commit":LEAN_COMMIT,"modules":list(MODULES),"allowed_axioms":sorted(ALLOWED),"commands":[],"dependencies":[]}
    logs = out / "logs" if args.logs else None
    try:
        require(packages.is_dir(),f"missing package mirror: {packages}")
        source={p.name:p.read_bytes() for p in HERE.iterdir() if p.is_file() and (p.suffix==".lean" or p.name in set(LOCKS)|{"lakefile.toml"})}
        for name,expected in LOCKS.items():
            observed=sha(source[name]);report.setdefault("source_sha256",{})[name]=observed;require(observed==expected,f"pin/hash mismatch: {name} {observed}")
        report["runner_sha256"] = sha(Path(__file__).read_bytes())
        manifest=json.loads(source["lake-manifest.json"]); pins=manifest["packages"]
        require({p.name for p in packages.iterdir()}=={p["name"] for p in pins},"package mirror inventory differs from manifest")
        report["source_sha256"].update({n:sha(v) for n,v in source.items() if n.endswith(".lean")})
        with tempfile.TemporaryDirectory(prefix="lean-v5-tier1-", dir=scratch_dir()) as td:
            project = Path(td)
            for name, contents in source.items():
                (project / name).write_bytes(contents)
            pkgdir=project/manifest["packagesDir"];pkgdir.mkdir(parents=True,exist_ok=True)
            for pin in pins:
                src=packages/pin["name"]
                head=subprocess.run(["git","-C",str(src),"rev-parse","--verify","HEAD"],capture_output=True,text=True,check=True).stdout.strip()
                origin=subprocess.run(["git","-C",str(src),"remote","get-url","origin"],capture_output=True,text=True,check=True).stdout.strip()
                dirty=subprocess.run(["git","-C",str(src),"status","--porcelain=v1","--untracked-files=all"],capture_output=True,text=True,check=True).stdout.strip()
                rec={"name":pin["name"],"locked_rev":pin["rev"],"observed_head":head,"origin":origin,"clean":not dirty};report["dependencies"].append(rec)
                require(head==pin["rev"] and origin.removesuffix(".git")==pin["url"].removesuffix(".git") and not dirty,f"dependency lock mismatch: {rec}")
                dst=pkgdir/pin["name"]
                subprocess.run(["git","clone","--quiet","--local","--no-hardlinks","--no-checkout",str(src),str(dst)],check=True)
                subprocess.run(["git","-C",str(dst),"remote","set-url","origin",pin["url"]],check=True)
                subprocess.run(["git","-C",str(dst),"checkout","--quiet","--detach",pin["rev"]],check=True)
            env={k:v for k,v in os.environ.items() if k in {"PATH","HOME","ELAN_HOME","TMPDIR","LANG","LC_ALL","LC_CTYPE","SSL_CERT_FILE","SSL_CERT_DIR","CURL_CA_BUNDLE","HTTP_PROXY","HTTPS_PROXY","ALL_PROXY","NO_PROXY","http_proxy","https_proxy","all_proxy","no_proxy","MATHLIB_CACHE_DIR","MATHLIB_CACHE_PARALLEL_MAX"}}
            env["GIT_TERMINAL_PROMPT"]="0";tc=["elan","run","--install",TOOLCHAIN];lake=[*tc,"lake","--no-ansi","--keep-toolchain","--wfail"]
            lv=command(tc+["lean","--version"],project,env,logs,"lean-version.txt",report).strip();require(f"version 4.36.0-rc2," in lv and f"commit {LEAN_COMMIT}," in lv,f"wrong Lean version: {lv}")
            command(tc+["lake", "--version"],project,env,logs,"lake-version.txt",report)
            if not args.from_source:
                roots = sorted({m for n, v in source.items() if n.endswith(".lean")
                                for m in re.findall(r"^(?:public )?import (Mathlib\.[A-Za-z0-9_.]+)$", v.decode(), re.M)})
                require(bool(roots), "no Mathlib import roots found")
                cache_log = command(lake+["exe", "cache", "get", *roots], project, env,
                                    logs, "mathlib-cache.txt", report)
                report["mathlib_cache"] = {"mode": "get", "roots": roots,
                                           "output_tail": cache_log.splitlines()[-8:]}
            else:
                lake.append("--no-cache")
                report["mathlib_cache"] = {"mode": "source-only"}
            command(lake+["build",*MODULES],project,env,logs,"lake-build.txt",report)
            output=command(lake+["env","lean","--json","-DwarningAsError=true","AuditAxioms.lean"],project,env,logs,"axiom-audit.jsonl",report)
            inventory={};evidence={}
            for line in output.splitlines():
                if not line.startswith("{"):continue
                row=json.loads(line);text=row.get("data","").strip();d=DECL.fullmatch(text)
                if d:
                    kind,name=d.groups();require(name not in inventory,f"duplicate declaration: {name}");inventory[name]=kind;continue
                m=AXIOM.fullmatch(text)
                if m:
                    name,axes=m.groups();require(name not in evidence,f"duplicate axiom output: {name}");evidence[name] = [ax.strip() for ax in axes.split(",")] if axes else [];continue
                if row.get("severity")=="error":raise RuntimeError(f"Lean audit error: {text}")
            counts={"theorem":sum(k=="theorem" for k in inventory.values()),"definition":sum(k=="definition" for k in inventory.values())}
            require(counts=={"theorem":54,"definition":2},f"declaration totals differ: {counts}")
            require(inventory.keys()==evidence.keys(),f"#print coverage mismatch: {sorted(inventory.keys()-evidence.keys())}; {sorted(evidence.keys()-inventory.keys())}")
            bad={n:sorted(set(ax)-ALLOWED) for n,ax in evidence.items() if set(ax)-ALLOWED};require(not bad,f"custom/unapproved axiom dependencies: {bad}")
            sources=[v.decode() for n,v in source.items() if n.endswith(".lean")]
            sorry=sum(len(re.findall(r"\bsorry\b",s)) for s in sources);custom=sum(len(re.findall(r"^\s*axiom\s",s,re.M)) for s in sources)
            require(sorry==0 and custom==0,f"source controls failed: sorry={sorry}, custom_axioms={custom}")
            report["audit"]={"direct_declarations":len(inventory),"counts":counts,"#print_axioms_queries":len(evidence),"observed_axioms":sorted({a for xs in evidence.values() for a in xs}),"disallowed_axiom_dependencies":bad,"declarations":{n:{"kind":inventory[n],"axioms":evidence[n]} for n in sorted(inventory)},"sorry_occurrences":sorry,"custom_axiom_declarations":custom}
        report["status"]="PASS_SCOPED_TIER_I_KERNEL";report["scope"]="Fresh pinned Lean kernel build and complete direct-declaration/#print axioms audit. Retains the 29 v4.1 theorem statements and adds finite-record results, specific Cartesian Goldstone algebra, static JT/æther ansatz identities, the exact fixed-beta TT angular integral, and scalar edge identities and limit. Not a proof of full continuum, microscopic QFT, moving-domain asymptotics, all-cut or interacting-pole claims.";report["finished_utc"]=utc()
    except Exception as e:report["error"]=f"{type(e).__name__}: {e}";report["finished_utc"]=utc()
    out.mkdir(parents=True,exist_ok=True);(out/"lean_v5_audit.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    print(f'{report["status"]}: {out / "lean_v5_audit.json"}', flush=True)
    return 0 if report["status"] == "PASS_SCOPED_TIER_I_KERNEL" else 1
if __name__=="__main__":sys.exit(main())
