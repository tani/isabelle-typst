# Copyright (C) 2026 Masaya Taniguchi
# SPDX-License-Identifier: 0BSD

{ lib, stdenv, isabelle, openjdk21_headless, scala_3, emptyDirectory }:

# Override inputs before evaluating the upstream build recipe. Removing the
# editor after installing the stock package would still download Electron.
(isabelle.override {
  openjdk21 = openjdk21_headless;
  scala_3 = scala_3.override { jre = openjdk21_headless; };
  # The Linux patch phase links this path only inside the discarded editor.
  electron = emptyDirectory;
}).overrideAttrs (old: {
  pname = "isabelle-headless";

  # Retain jEdit classes used by Isabelle/Scala and the document engine.
  postPatch = old.postPatch + ''
    sed -i -e '/^contrib\/vscodium-/d' -e '/^contrib\/vscode_extension-/d' etc/components
    rm -rf contrib/vscodium-* contrib/vscode_extension-*
    echo 'ISABELLE_JAVA_SYSTEM_OPTIONS="$ISABELLE_JAVA_SYSTEM_OPTIONS -Djava.awt.headless=true"' >> etc/settings
  '' + lib.optionalString stdenv.hostPlatform.isLinux ''
    # nixpkgs removes libfontmanager.so from headless OpenJDK. Isabelle's
    # build store registers AWT fonts even for HOL sessions without a GUI.
    substituteInPlace src/Pure/Build/build.scala \
      --replace-fail 'Isabelle_Fonts.init()' '()'
  '';

  # Install the command-line tools without the desktop entry and icons.
  desktopItem = null;
  installPhase = ''
    mkdir -p "$out/bin"
    mv "$TMP/$dirname" "$out"
    cd "$out/$dirname"
    bin/isabelle install "$out/bin"
  '';
})
