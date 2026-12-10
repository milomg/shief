-- A version counter instead of subscriber arrays: no RC cycles, no unmount leaks.
namespace Shief.Shared

initialize globalVersion : IO.Ref UInt64 ← IO.mkRef 1
initialize dirtyFlushers : IO.Ref (Array (BaseIO Unit)) ← IO.mkRef #[]

@[inline] def getGlobalVersion : BaseIO UInt64 := globalVersion.get

def bumpGlobal : BaseIO UInt64 := do
  let v := (← globalVersion.get) + 1
  globalVersion.set v
  return v

@[inline] def scheduleFlush (f : BaseIO Unit) : BaseIO Unit :=
  dirtyFlushers.modify (·.push f)

def flushAll : BaseIO Unit := do
  let fs ← dirtyFlushers.swap #[]
  for f in fs do f

end Shief.Shared
