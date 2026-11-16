{
  description = "ac-lang: the pinned toolchain: Lean (the version in lean-toolchain, official build) and the scripts' tools";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      pkgs = nixpkgs.legacyPackages.x86_64-linux;
      version = pkgs.lib.removePrefix "leanprover/lean4:v" (pkgs.lib.fileContents ./lean-toolchain);
      # The official release, so that Mathlib's cache fits it; patched to run on NixOS. Natively compiled
      # code (lake exe ...) is linked by nixpkgs' cc, which makes NixOS binaries.
      lean = pkgs.stdenv.mkDerivation {
        pname = "lean4";
        inherit version;
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
          # Changes with lean-toolchain: `nix-prefetch-url <url>` gives the new one.
          hash = "sha256-yqqYNWCYyF3A/LvSjh7GbznrZVGCmXK3Uv8g4ShrZGs=";
        };
        nativeBuildInputs = [ pkgs.zstd pkgs.autoPatchelfHook pkgs.makeWrapper ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
        dontStrip = true;
        installPhase = ''
          cp -r . $out
          wrapProgram $out/bin/lake --set-default LEAN_CC ${pkgs.writeShellScript "lean-cc" ''
            exec ${pkgs.stdenv.cc}/bin/cc "$@" -L${placeholder "out"}/lib -L${placeholder "out"}/lib/lean
          ''}
        '';
      };
    in {
      packages.x86_64-linux.default = lean;
      devShells.x86_64-linux.default = pkgs.mkShell {
        packages = [ lean ] ++ (with pkgs; [ git python3 coreutils gnugrep gnused ]);
      };
    };
}
