# Files from other repositories

These files are copied unchanged. Everything else in this repository is new.

## lean/RamseyIncrement/

The 20 files Basic, Cone, RamseyNumber, SpecialLift, Transport, R1658/Defect and the 14 files in R1212/ come from [r1212-1661-palomar](https://github.com/YueMa0/r1212-1661-palomar), commit 3e1febcffd930b4ed65b6bf52bdc7760871c958e. That repository ported them to Lean 4.35.0; its UPSTREAM.md lists the changes. Before that they come from:

- Basic, Cone, RamseyNumber, SpecialLift and Transport: Milos Tatarevic's [ramsey-increment-theorem](https://github.com/milostatarevic/ramsey-increment-theorem), under its MIT license; the copyright notice is in LICENSE;
- R1212/: [r1212-1642](https://github.com/YueMa0/r1212-1642);
- R1658/Defect: [r1212-1658](https://github.com/YueMa0/r1212-1658).

lean/RamseyIncrement.lean, which only imports modules, is new.

## verify/

bruteforce_kclique.c and check_bruteforce_output.py come from [r1212-1661](https://github.com/YueMa0/r1212-1661), commit 2016a04.

## Checking

```bash
git clone https://github.com/YueMa0/r1212-1661-palomar /tmp/palomar
git -C /tmp/palomar checkout 3e1febcffd930b4ed65b6bf52bdc7760871c958e
git clone https://github.com/YueMa0/r1212-1661 /tmp/r1212-1661
(cd lean && find RamseyIncrement -name '*.lean' -exec cmp {} /tmp/palomar/{} \;)
cmp verify/bruteforce_kclique.c /tmp/r1212-1661/verify/bruteforce_kclique.c
cmp verify/check_bruteforce_output.py /tmp/r1212-1661/verify/check_bruteforce_output.py
```

The commands print nothing if the files are unchanged.
