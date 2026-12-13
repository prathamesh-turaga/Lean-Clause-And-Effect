# Lean: Clause and Effect

Exercise files for the Lean part of a SAT/SMT workshop: three sessions of 1.5 hours.
You will write a small SAT solver in Lean 4, then prove things about it.
No previous Lean experience is needed.

> **Draft.** These files will change before the workshop. Before each session, update
> your copy with `git pull` (or download the ZIP again).

## Install before the workshop

Please do this before the first session. It takes about 15 minutes, most of it downloading.
If something goes wrong, see [Troubleshooting](#troubleshooting).

### 1. Install VS Code and the Lean 4 extension

1. Install [Visual Studio Code](https://code.visualstudio.com/).
2. In VS Code, open the Extensions view (the four-squares icon on the left), search for
   **Lean 4**, and install the extension published by **leanprover**.
3. The extension opens a setup guide. Follow it to install **elan**, the program that
   installs and manages Lean versions. You can also install elan by hand, following
   [lean-lang.org/install](https://lean-lang.org/install/).

### 2. Get the workshop files

With Git:

```bash
git clone https://github.com/prathamesh-turaga/Lean-Clause-And-Effect.git
cd Lean-Clause-And-Effect
```

Without Git: on the GitHub page, click **Code → Download ZIP**, unzip it, and open a terminal
in the unzipped folder.

### 3. Build once

In that folder, run:

```bash
lake build
```

The first time, this downloads the exact Lean version the files use (Lean 4.36.0, a few
hundred MB), then checks every file. It should end with `Build completed successfully`.
Warnings saying `declaration uses 'sorry'` are expected: those are the exercises.

### 4. Check that it works

1. In VS Code, use **File → Open Folder** and open the `Lean-Clause-And-Effect` folder.
   Open the folder, not a single file.
2. Open `SATSMT/Exercises/S1_Programming.lean`.
3. Click on the line `#eval strange_add 3 4`. The **Lean Infoview** panel on the right should
   show `10`. If the panel is not open, click the `∀` icon at the top right of the editor and
   choose *Toggle Infoview*.

If you see `10`, you are ready.

## What is in here

| File | Session |
|---|---|
| `SATSMT/Exercises/S1_Programming.lean` | 1: write a SAT solver, check it on examples |
| `SATSMT/Exercises/S2_Proving.lean` | 2: prove your programs correct for every input |
| `SATSMT/Automation.lean`, `SATSMT/CertificateDemo.lean`, `SATSMT/Tactics.lean` | 3: let solvers find proofs |
| `SATSMT/Basic.lean` | definitions shared by Sessions 2 and 3 |
| `CheatSheet.md` | one page of syntax and tactics |

Exercises are marked `**TO DO:**`. Replace each `sorry` with your answer.

Session 3 uses `bv_decide`, which calls the SAT solver CaDiCaL. CaDiCaL comes with Lean,
so there is nothing extra to install.

## No installation? Use the browser

For Sessions 1 and 2 you can use [live.lean-lang.org](https://live.lean-lang.org/) instead:

* Session 1: paste the whole of `S1_Programming.lean`.
* Session 2: paste `SATSMT/Basic.lean` first, then `S2_Proving.lean` below it, and delete the
  line `import SATSMT.Basic`.

The web editor may run a different Lean version, so a few things can behave differently.
Session 3 needs a local installation.

## Troubleshooting

* **`lake: command not found`.** elan is not installed, or the terminal was opened before it
  was. Close and reopen the terminal (or VS Code), then try again.
* **Red errors on every `import` line in VS Code.** Run `lake build` in the folder first, then
  in VS Code run the command *Lean 4: Restart File* (Ctrl+Shift+P, or Cmd+Shift+P on a Mac).
* **"Imports are out of date".** Click *Restart File* in the message.
* **The Infoview stays empty.** Check that you opened the folder (step 4.1), not a single file.
* **Windows:** if the download is very slow or blocked, your antivirus may be scanning it.
  Waiting usually works.
