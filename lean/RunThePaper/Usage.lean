/-!
# Usage lines of the executables

Each executable prints its usage and exits 2 until it is implemented; the
check command and CI rely on that contract.
-/

namespace RunThePaper

/-- The usage line of an executable, printed when it has nothing else to say. -/
def usage (exe : String) (args : String) : String :=
  s!"usage: lake exe {exe} {args}"

/-- Print the usage line and exit 2. -/
def usageExit (exe : String) (args : String) : IO UInt32 := do
  IO.println (usage exe args)
  return 2

end RunThePaper
