{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";

    flake-utils.url = "github:numtide/flake-utils";

  };
  outputs = inputs@{ self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
        agda = pkgs.agda.withPackages (p: [ p.standard-library p._1lab ]);
      in
      {
        formatter = pkgs.nixpkgs-fmt;
        devShells.default =
          pkgs.mkShell {
            buildInputs = [
              agda
            ];
          };
      });
}
