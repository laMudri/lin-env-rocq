{ stdenv, nix-gitignore, rocq-core, rocqPackages }:
stdenv.mkDerivation {
  name = "lin-env-rocq";
  src = nix-gitignore.gitignoreSource [] ./.;
  buildInputs = [ (rocq-core.withPackages (ps: with ps; [ equations ]))
		];
  buildPhase = ''
  '';
  installPhase = "";
}
