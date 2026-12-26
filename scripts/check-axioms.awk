# Input files are Audit.lean followed by the stdout from running Lean on it.
FNR == NR {
    if ($1 == "#print" && $2 == "axioms") {
        if (++requested[$3] > 1) {
            print "Duplicate axiom request for " $3 > "/dev/stderr"
            bad = 1
        }
        total++
    }
    next
}
/^'[^']+' (depends on axioms: |does not depend on any axioms)/ {
    split($0, part, "'")
    name = part[2]
    if (!(name in requested) || ++reports[name] != 1) {
        print "Unexpected axiom report for " name > "/dev/stderr"
        bad = 1
    }
    if ($0 ~ /does not depend on any axioms$/) next
    if ($0 !~ /depends on axioms: \[(Classical.choice|Quot.sound|propext)(, (Classical.choice|Quot.sound|propext))*\]$/) {
        print "Unexpected dependency in " $0 > "/dev/stderr"
        bad = 1
    }
}
END {
    for (name in requested) {
        if (reports[name] != 1) {
            print "Missing or repeated report for " name > "/dev/stderr"
            bad = 1
        }
    }
    if (bad || !total) exit 1
    print "Checked " total " axiom reports."
}
