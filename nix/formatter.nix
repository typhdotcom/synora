# treefmt owns everything that rewrites files. Only enable formatters whose
# edits are semantics-preserving -- `nix fmt` applies them silently.
{
  inputs,
  lib,
  config,
  ...
}:
let
  inherit (config.typh) ownedPaths checkRoot;
in
{
  perSystem =
    { pkgs, ... }:
    let
      treefmt = inputs.treefmt-nix.lib.evalModule pkgs {
        projectRootFile = "flake.nix";

        settings.global.excludes = [
          ".copier-answers.yml"
          "Manifest.toml"
          "lake-manifest.json"
          "package-lock.json"
          "pnpm-lock.yaml"
          "*.min.js"
          "*.min.css"
        ];

        settings.formatter.runic = {
          command = "${pkgs.julia.withPackages [ "Runic" ]}/bin/julia";
          options = [
            "-m"
            "Runic"
            "--inplace"
          ];
          includes = [ "*.jl" ];
        };

        programs = {
          nixfmt.enable = true;

          mdformat = {
            enable = true;
            plugins = ps: [ ps.mdformat-front-matters ];
            settings.number = true;
          };

          ruff-format.enable = true;
          rustfmt.enable = true;
          gofmt.enable = true;
          stylua = {
            enable = true;
            settings = {
              indent_type = "Spaces";
              indent_width = 2;
            };
          };

          zig.enable = true;
          clang-format.enable = true;
          qmlformat.enable = true;
          cue.enable = true;
          taplo.enable = true;
          xmllint.enable = true;
          shfmt.enable = true;
          just.enable = true;
          d2.enable = true;
          dockerfmt.enable = true;
          nbstripout.enable = true;
          keep-sorted.enable = true;

          prettier = {
            enable = true;
            excludes = [
              "*.md"
              "*.mdx"
            ];
          };
        };
      };
    in
    {
      formatter = pkgs.writeShellScriptBin "treefmt" (
        ''
          root=$(jj root --ignore-working-copy 2>/dev/null)
          git=$(git rev-parse --show-toplevel 2>/dev/null)
          if [ -n "$root" ] && [ "''${git#"$root"/}" = "$git" ]; then
            walk=jujutsu
          else
            walk=git root=$git
          fi
        ''
        + lib.optionalString (ownedPaths != null) ''
          if [ $# -eq 0 ]; then
            cd "$root"
            set -- ${lib.escapeShellArgs ownedPaths}
          fi
        ''
        + ''
          exec ${treefmt.config.build.wrapper}/bin/treefmt --walk "$walk" "$@"
        ''
      );

      checks.formatting = treefmt.config.build.check checkRoot;
    };
}
