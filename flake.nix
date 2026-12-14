# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: 0BSD

{
  description = "Isabelle/Typst v0.5 development environment";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
  outputs = { self, nixpkgs }:
    let
      forSystems = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
    in {
      packages = forSystems (system: {
        isabelle-headless = nixpkgs.legacyPackages.${system}.callPackage ./nix/isabelle-headless.nix { };
      });
      devShells = forSystems (system:
        let pkgs = nixpkgs.legacyPackages.${system};
        in {
          default = pkgs.mkShellNoCC {
            packages = [ self.packages.${system}.isabelle-headless pkgs.typst ];
          };
        });
    };
}
