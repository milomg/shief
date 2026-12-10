import Shief.Compiler

namespace Examples.Whiteboard

structure Shape where
  kind     : UInt32
  x        : Float
  y        : Float
  ox       : Float
  oy       : Float
  w        : Float
  h        : Float
  d        : String
  stroke   : String
  fill     : String
  selected : Bool
  deriving BEq, Inhabited, Shief.Store

def tool : Shief.Context UInt32 := ⟨0⟩
def zoom : Shief.Context Float := ⟨1.0⟩
def ink : Shief.Context String := ⟨"#1d1d1d"⟩

namespace Tool
def select : UInt32 := 0
def hand : UInt32 := 1
def draw : UInt32 := 2
def rect : UInt32 := 3
def ellipse : UInt32 := 4
def line : UInt32 := 5
end Tool

namespace Kind
def rect : UInt32 := 0
def ellipse : UInt32 := 1
def path : UInt32 := 2
end Kind

def rectPath (w h : Float) : String := s!"M0 0H{w}V{h}H0Z"

def ellipsePath (w h : Float) : String :=
  let rx := w / 2
  let ry := h / 2
  s!"M0 {ry}A{rx} {ry} 0 1 0 {w} {ry}A{rx} {ry} 0 1 0 0 {ry}Z"

def kindPath (kind : UInt32) (w h : Float) : String :=
  if kind == Kind.ellipse then ellipsePath w h else rectPath w h

def fillFor (stroke : String) : String :=
  if stroke == "#e03131" then "#ffe3e3"
  else if stroke == "#1971c2" then "#d0ebff"
  else if stroke == "#2f9e44" then "#d3f9d8"
  else if stroke == "#f08c00" then "#fff3bf"
  else "#f1f3f5"

def palette : Array String := #["#1d1d1d", "#e03131", "#1971c2", "#2f9e44", "#f08c00"]

@[inline] def fmin (a b : Float) : Float := if a < b then a else b
@[inline] def fmax (a b : Float) : Float := if a > b then a else b
@[inline] def fabs (a : Float) : Float := if a < 0 then -a else a

@[inline] def nextRand (seed : UInt32) : UInt32 :=
  let x := seed ^^^ (seed <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

end Examples.Whiteboard
