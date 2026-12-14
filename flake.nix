# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: GPL-3.0-or-later

{
  description = "Isabelle/Typst v0.5 development environment";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";
  outputs = { nixpkgs, ... }:
    let
      forSystems = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
    in {
      devShells = forSystems (system:
        let pkgs = nixpkgs.legacyPackages.${system};
        in {
          default = pkgs.mkShellNoCC {
            packages = with pkgs; [ isabelle typst python3 ];
          };
        });
    };
}
