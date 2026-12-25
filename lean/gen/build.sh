#!/bin/sh
# assembles the files: prelude + parts + end; run from the folder gen
b() { out=$1; shift; { cat prelude.lean; for p in "$@"; do cat $p.body.lean; echo; done; echo 'end CU76'; } > ../$out.lean; }
b LockRule funding locks losers lockrule.axioms
b RuleV funding rulev rank shrink rulev.axioms
b NoRule funding locks norule goodset norule.axioms
b AllCommittees funding small ejrplus small.axioms
b FreeSets funding free free.axioms
