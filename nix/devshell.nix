{ inputs, self, ... }:
{
  perSystem =
    { pkgs, system, ... }:
    let
      math = inputs.math.packages.${system};
    in
    {
      checks.docs = pkgs.runCommand "check-synora-docs" { } ''
        ${math.math-docs}/bin/math-docs check ${self}
        touch "$out"
      '';

      devShells.default = pkgs.mkShell {
        packages = [
          math.math-docs
          math.blueprint
          math.verify
          pkgs.bubblewrap
          pkgs.curl
          pkgs.elan
          pkgs.gap
          pkgs.git
          pkgs.julia-bin
          pkgs.nushell
          pkgs.python3
          pkgs.uv
        ];

        shellHook = ''
          export ELAN_HOME="''${ELAN_HOME:-$HOME/.elan}"
          # Comparator looks up nanoda_bin on PATH. Elan has no proxy for it.
          if [ -f lean-toolchain ] && toolchain=$(lean --print-prefix); then
            export PATH="$PATH:$toolchain/bin"
          fi
        '';
      };
    };
}
