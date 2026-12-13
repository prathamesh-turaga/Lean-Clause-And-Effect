# Lean: Clause and Effect

Exercise files for the Lean part of a SAT/SMT workshop: three sessions of 1.5 hours.
You will write a small SAT solver in Lean 4, then prove things about it.
No previous Lean experience is needed.

> **Draft.** These files will change before the workshop. Before each session, update
> your copy with `git pull` (or download the ZIP again), or reopen the browser links below.

## Two ways to take part

| | **A. Install Lean** (recommended) | **B. Use the browser** |
|---|---|---|
| Setup | about 15 minutes, before the workshop | none |
| Sessions 1 and 2 | ✓ | ✓ |
| Session 3 | ✓ | follow along on the projector |
| Your work is saved | in your files | only while the tab is open: copy it somewhere |

If you can, install Lean (A). Keep the browser (B) as a fallback in case something goes wrong
on the day.

---

## A. Install Lean

### A1. Install VS Code and the Lean 4 extension

1. Install [Visual Studio Code](https://code.visualstudio.com/).
2. Install the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4):
   in VS Code, open the Extensions view (the four-squares icon on the left), search for
   **Lean 4**, and install the one published by **leanprover**.

### A2. Install elan (the Lean installer)

**elan** installs Lean and picks the right Lean version for each project. Use **one** of
these ways:

* **From VS Code (easiest).** After installing the extension, a setup guide opens. Follow it;
  it installs elan for you. If it does not open, press Ctrl+Shift+P (Cmd+Shift+P on a Mac),
  type `Lean 4: Docs: Show Setup Guide`, and follow it.
* **From a terminal, on Linux or macOS:**

  ```bash
  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
  ```

  Press Enter to accept the default options. Then close the terminal and open a new one.

* **From a terminal, on Windows** (Command Prompt, or PowerShell 7.4.1 or newer):

  ```powershell
  curl -O --location https://elan.lean-lang.org/elan-init.ps1
  powershell -ExecutionPolicy Bypass -f elan-init.ps1
  del elan-init.ps1
  ```

  Then close the terminal and open a new one.

To check: in a new terminal, `elan --version` should print a version number.
Official instructions: [lean-lang.org/install](https://lean-lang.org/install/) (the VS Code
route), [lean-lang.org/install/manual](https://lean-lang.org/install/manual) (other ways), and
the [elan page](https://github.com/leanprover/elan) (terminal commands, downloadable releases).

### A3. Get the workshop files

With Git:

```bash
git clone https://github.com/prathamesh-turaga/Lean-Clause-And-Effect.git
cd Lean-Clause-And-Effect
```

Without Git: on the GitHub page, click **Code → Download ZIP**, unzip it, and open a terminal
in the unzipped folder.

### A4. Build once

In that folder, run:

```bash
lake build
```

The first time, this downloads the exact Lean version the files use (Lean 4.36.0, a few
hundred MB), then checks every file. It should end with `Build completed successfully`.
Warnings saying `declaration uses 'sorry'` are expected: those are the exercises.

### A5. Check that it works

1. In VS Code, use **File → Open Folder** and open the `Lean-Clause-And-Effect` folder.
   Open the folder, not a single file.
2. Open `SATSMT/Exercises/S1_Programming.lean`.
3. Click on the line `#eval strange_add 3 4`. The **Lean Infoview** panel on the right should
   show `10`. If the panel is not open, click the `∀` icon at the top right of the editor and
   choose *Toggle Infoview*.

If you see `10`, you are ready.

---

## B. Use the browser (no installation)

[live.lean-lang.org](https://live.lean-lang.org/) runs Lean in your browser. These links open
the exercise files directly:

* **Session 1:** [open in the browser](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fprathamesh-turaga%2FLean-Clause-And-Effect%2Fmain%2Fweb%2FS1_Programming.lean)
* **Session 2:** [open in the browser](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fprathamesh-turaga%2FLean-Clause-And-Effect%2Fmain%2Fweb%2FS2_Proving.lean)
  (the definitions from `SATSMT/Basic.lean` are already pasted in at the top)

The results appear in the panel on the right, as in VS Code. If a link does not load, open
the file in the [`web/`](web/) folder on GitHub, click *Raw*, copy everything, and paste it
into [live.lean-lang.org](https://live.lean-lang.org/).

Things to know:

* **Save your work.** The browser does not keep your answers when you close the tab. Copy them
  into a text file now and then.
* **Lean version.** The web editor may run a different Lean version from 4.36.0, so an
  occasional message can differ. Tell us if something looks wrong.
* **Session 3** uses `bv_decide`, which runs the SAT solver CaDiCaL on your machine. That
  needs the installed version (A). In the browser, follow along on the projector.

---

## What is in here

| File | Session |
|---|---|
| `SATSMT/Exercises/S1_Programming.lean` | 1: write a SAT solver, check it on examples |
| `SATSMT/Exercises/S2_Proving.lean` | 2: prove your programs correct for every input |
| `SATSMT/Session3/` (`Automation.lean`, `CertificateDemo.lean`, `Tactics.lean`) | 3: let solvers find proofs |
| `SATSMT/Basic.lean` | definitions shared by Sessions 2 and 3 |
| `SATSMT/S2Facts.lean` | facts that Session 2 uses without proving them, with their proofs |
| `web/` | browser versions of the Session 1 and 2 files |
| `CheatSheet.md` | one page of syntax and tactics |

Exercises are marked `**Exercise:**`. Replace each `sorry` with your answer.

CaDiCaL, the SAT solver used in Session 3, comes with Lean, so there is nothing extra to
install.

## Troubleshooting

* **`lake: command not found` or `elan: command not found`.** elan is not installed, or the
  terminal was opened before it was. Close and reopen the terminal (or VS Code), then try again.
* **Red errors on every `import` line in VS Code.** Run `lake build` in the folder first, then
  in VS Code run the command *Lean 4: Restart File* (Ctrl+Shift+P, or Cmd+Shift+P on a Mac).
* **"Imports are out of date".** Click *Restart File* in the message.
* **The Infoview stays empty.** Check that you opened the folder (step A5.1), not a single file.
* **Windows:** if the download is very slow or blocked, your antivirus may be scanning it.
  Waiting usually works.
* **Nothing works on the day?** Use the browser links (B) and ask for help in the break.
