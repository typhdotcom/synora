def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  check   run flake checks, build Synora and Headlines with --wfail, and audit axioms"
    print "  build   compile the Lean library and Headlines"
    print "  axioms  audit axioms of all headline theorems under --trust=0"
    print "  verify  run Comparator verification (math-verify)"
    print "  docs    check documentation links and structure (math-docs check)"
    print "  cache   fetch prebuilt mathlib artifacts"
    print "  fmt     rewrite the tree with the flake's formatters"
}

# Full pre-commit gate: flake lints/docs/formatting, Lean build with --wfail, and --trust=0 axiom audit.
def "main check" [] {
    nix flake check
    lake build Synora comparator.Solution --wfail
    lake build comparator.Challenge
    lake env lean --trust=0 comparator/axiom-audit.lean
}

# Compile the Lean library and Comparator modules
def "main build" [] {
    lake build Synora comparator.Solution --wfail
    lake build comparator.Challenge
}

# Audit axioms of all headline theorems
def "main axioms" [] {
    lake env lean --trust=0 comparator/axiom-audit.lean
}

# Run independent Comparator verification
def "main verify" [] {
    math-verify
}

# Check documentation links and structure
def "main docs" [] {
    math-docs check
}

# Fetch prebuilt mathlib artifacts
def "main cache" [] {
    lake exe cache get
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}
