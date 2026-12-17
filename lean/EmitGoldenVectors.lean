import SafeFFICert

/-!
# EmitGoldenVectors — Executable Pure-`Init` Lean 4.37.0 Golden Vector Emitter

Run from `lean/`:
`lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`

Writes `../artifacts/golden_vectors.json` and `../artifacts/golden_vectors.json.sha256`
(resolving paths cleanly whether invoked from repo root or `lean/`).
-/

def main : IO Unit := do
  let json := SafeFFICert.goldenVectorsJson
  let digest := SafeFFICert.sha256Hex json.toUTF8
  let emptyDigest := SafeFFICert.sha256Hex ByteArray.empty
  if emptyDigest != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" then
    throw <| IO.userError s!"SHA-256 self-test failed: {emptyDigest}"
  let cwd ← IO.currentDir
  let outDir : System.FilePath :=
    if (cwd / "lakefile.toml").toString.endsWith "lakefile.toml" && (← (cwd / "lakefile.toml").pathExists) then
      cwd / ".." / "artifacts"
    else
      cwd / "artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.json.sha256"
  IO.FS.writeFile jsonPath json
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"Emitted {jsonPath} (sha256={digest})"
