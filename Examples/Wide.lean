-- A component with more reactive values than it has dirty bits.
import Shief.Compiler

namespace Examples.Wide

namespace Meter

shief_model where
  prop value : UInt32
  memo high  : Bool := value >= 3

shief_view {
  <span id="meter" class:high={high}>{toString value}</span>
}

end Meter

namespace WideApp

shief_model where
  signal c0 : UInt32 := 0
  signal c1 : UInt32 := 0
  signal c2 : UInt32 := 0
  signal c3 : UInt32 := 0
  signal c4 : UInt32 := 0
  signal c5 : UInt32 := 0
  signal c6 : UInt32 := 0
  signal c7 : UInt32 := 0
  signal c8 : UInt32 := 0
  signal c9 : UInt32 := 0
  signal c10 : UInt32 := 0
  signal c11 : UInt32 := 0
  signal c12 : UInt32 := 0
  signal c13 : UInt32 := 0
  signal c14 : UInt32 := 0
  signal c15 : UInt32 := 0
  signal c16 : UInt32 := 0
  signal c17 : UInt32 := 0
  signal c18 : UInt32 := 0
  signal c19 : UInt32 := 0
  signal c20 : UInt32 := 0
  signal c21 : UInt32 := 0
  signal c22 : UInt32 := 0
  signal c23 : UInt32 := 0
  signal c24 : UInt32 := 0
  signal c25 : UInt32 := 0
  signal c26 : UInt32 := 0
  signal c27 : UInt32 := 0
  signal c28 : UInt32 := 0
  signal c29 : UInt32 := 0
  signal c30 : UInt32 := 0
  signal c31 : UInt32 := 0
  signal c32 : UInt32 := 0
  signal c33 : UInt32 := 0
  signal c34 : UInt32 := 0
  signal c35 : UInt32 := 0
  signal c36 : UInt32 := 0
  signal c37 : UInt32 := 0
  signal c38 : UInt32 := 0
  signal c39 : UInt32 := 0
  signal c40 : UInt32 := 0
  signal c41 : UInt32 := 0
  signal c42 : UInt32 := 0
  signal c43 : UInt32 := 0
  signal c44 : UInt32 := 0
  signal c45 : UInt32 := 0
  signal c46 : UInt32 := 0
  signal c47 : UInt32 := 0
  signal c48 : UInt32 := 0
  signal c49 : UInt32 := 0
  signal c50 : UInt32 := 0
  signal c51 : UInt32 := 0
  signal c52 : UInt32 := 0
  signal c53 : UInt32 := 0
  signal c54 : UInt32 := 0
  signal c55 : UInt32 := 0
  signal c56 : UInt32 := 0
  signal c57 : UInt32 := 0
  signal c58 : UInt32 := 0
  signal c59 : UInt32 := 0
  signal c60 : UInt32 := 0
  signal c61 : UInt32 := 0
  signal c62 : UInt32 := 0
  signal c63 : UInt32 := 0
  signal c64 : UInt32 := 0
  signal c65 : UInt32 := 0
  signal c66 : UInt32 := 0
  signal c67 : UInt32 := 0
  signal c68 : UInt32 := 0
  signal c69 : UInt32 := 0
  signal c70 : UInt32 := 0
  signal c71 : UInt32 := 0
  memo total : UInt32 := c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 + c16 + c17 + c18 + c19 + c20 + c21 + c22 + c23 + c24 + c25 + c26 + c27 + c28 + c29 + c30 + c31 + c32 + c33 + c34 + c35 + c36 + c37 + c38 + c39 + c40 + c41 + c42 + c43 + c44 + c45 + c46 + c47 + c48 + c49 + c50 + c51 + c52 + c53 + c54 + c55 + c56 + c57 + c58 + c59 + c60 + c61 + c62 + c63 + c64 + c65 + c66 + c67 + c68 + c69 + c70 + c71
  memo tail  : UInt32 := c69 + c70 + c71

def inc0 : ActionM Unit := c0.modify (· + 1)
def inc1 : ActionM Unit := c1.modify (· + 1)
def inc2 : ActionM Unit := c2.modify (· + 1)
def inc3 : ActionM Unit := c3.modify (· + 1)
def inc4 : ActionM Unit := c4.modify (· + 1)
def inc5 : ActionM Unit := c5.modify (· + 1)
def inc6 : ActionM Unit := c6.modify (· + 1)
def inc7 : ActionM Unit := c7.modify (· + 1)
def inc8 : ActionM Unit := c8.modify (· + 1)
def inc9 : ActionM Unit := c9.modify (· + 1)
def inc10 : ActionM Unit := c10.modify (· + 1)
def inc11 : ActionM Unit := c11.modify (· + 1)
def inc12 : ActionM Unit := c12.modify (· + 1)
def inc13 : ActionM Unit := c13.modify (· + 1)
def inc14 : ActionM Unit := c14.modify (· + 1)
def inc15 : ActionM Unit := c15.modify (· + 1)
def inc16 : ActionM Unit := c16.modify (· + 1)
def inc17 : ActionM Unit := c17.modify (· + 1)
def inc18 : ActionM Unit := c18.modify (· + 1)
def inc19 : ActionM Unit := c19.modify (· + 1)
def inc20 : ActionM Unit := c20.modify (· + 1)
def inc21 : ActionM Unit := c21.modify (· + 1)
def inc22 : ActionM Unit := c22.modify (· + 1)
def inc23 : ActionM Unit := c23.modify (· + 1)
def inc24 : ActionM Unit := c24.modify (· + 1)
def inc25 : ActionM Unit := c25.modify (· + 1)
def inc26 : ActionM Unit := c26.modify (· + 1)
def inc27 : ActionM Unit := c27.modify (· + 1)
def inc28 : ActionM Unit := c28.modify (· + 1)
def inc29 : ActionM Unit := c29.modify (· + 1)
def inc30 : ActionM Unit := c30.modify (· + 1)
def inc31 : ActionM Unit := c31.modify (· + 1)
def inc32 : ActionM Unit := c32.modify (· + 1)
def inc33 : ActionM Unit := c33.modify (· + 1)
def inc34 : ActionM Unit := c34.modify (· + 1)
def inc35 : ActionM Unit := c35.modify (· + 1)
def inc36 : ActionM Unit := c36.modify (· + 1)
def inc37 : ActionM Unit := c37.modify (· + 1)
def inc38 : ActionM Unit := c38.modify (· + 1)
def inc39 : ActionM Unit := c39.modify (· + 1)
def inc40 : ActionM Unit := c40.modify (· + 1)
def inc41 : ActionM Unit := c41.modify (· + 1)
def inc42 : ActionM Unit := c42.modify (· + 1)
def inc43 : ActionM Unit := c43.modify (· + 1)
def inc44 : ActionM Unit := c44.modify (· + 1)
def inc45 : ActionM Unit := c45.modify (· + 1)
def inc46 : ActionM Unit := c46.modify (· + 1)
def inc47 : ActionM Unit := c47.modify (· + 1)
def inc48 : ActionM Unit := c48.modify (· + 1)
def inc49 : ActionM Unit := c49.modify (· + 1)
def inc50 : ActionM Unit := c50.modify (· + 1)
def inc51 : ActionM Unit := c51.modify (· + 1)
def inc52 : ActionM Unit := c52.modify (· + 1)
def inc53 : ActionM Unit := c53.modify (· + 1)
def inc54 : ActionM Unit := c54.modify (· + 1)
def inc55 : ActionM Unit := c55.modify (· + 1)
def inc56 : ActionM Unit := c56.modify (· + 1)
def inc57 : ActionM Unit := c57.modify (· + 1)
def inc58 : ActionM Unit := c58.modify (· + 1)
def inc59 : ActionM Unit := c59.modify (· + 1)
def inc60 : ActionM Unit := c60.modify (· + 1)
def inc61 : ActionM Unit := c61.modify (· + 1)
def inc62 : ActionM Unit := c62.modify (· + 1)
def inc63 : ActionM Unit := c63.modify (· + 1)
def inc64 : ActionM Unit := c64.modify (· + 1)
def inc65 : ActionM Unit := c65.modify (· + 1)
def inc66 : ActionM Unit := c66.modify (· + 1)
def inc67 : ActionM Unit := c67.modify (· + 1)
def inc68 : ActionM Unit := c68.modify (· + 1)
def inc69 : ActionM Unit := c69.modify (· + 1)
def inc70 : ActionM Unit := c70.modify (· + 1)
def inc71 : ActionM Unit := c71.modify (· + 1)

def resetAll : ActionM Unit := do
  c0.set 0
  c1.set 0
  c2.set 0
  c3.set 0
  c4.set 0
  c5.set 0
  c6.set 0
  c7.set 0
  c8.set 0
  c9.set 0
  c10.set 0
  c11.set 0
  c12.set 0
  c13.set 0
  c14.set 0
  c15.set 0
  c16.set 0
  c17.set 0
  c18.set 0
  c19.set 0
  c20.set 0
  c21.set 0
  c22.set 0
  c23.set 0
  c24.set 0
  c25.set 0
  c26.set 0
  c27.set 0
  c28.set 0
  c29.set 0
  c30.set 0
  c31.set 0
  c32.set 0
  c33.set 0
  c34.set 0
  c35.set 0
  c36.set 0
  c37.set 0
  c38.set 0
  c39.set 0
  c40.set 0
  c41.set 0
  c42.set 0
  c43.set 0
  c44.set 0
  c45.set 0
  c46.set 0
  c47.set 0
  c48.set 0
  c49.set 0
  c50.set 0
  c51.set 0
  c52.set 0
  c53.set 0
  c54.set 0
  c55.set 0
  c56.set 0
  c57.set 0
  c58.set 0
  c59.set 0
  c60.set 0
  c61.set 0
  c62.set 0
  c63.set 0
  c64.set 0
  c65.set 0
  c66.set 0
  c67.set 0
  c68.set 0
  c69.set 0
  c70.set 0
  c71.set 0

shief_app manifest:="dist/wide-manifest.js" {
  <main id="wide">
    <p id="total">{toString total}</p>
    <p id="tail">{toString tail}</p>
    <Show when={tail > 1}><p id="many">"many"</p></Show>
    <Meter value={c71} />
    <button id="reset" type="button" on:click={resetAll}>"Reset"</button>
    <div class="counters">
      <button id="b0" type="button" on:click={inc0}>{toString c0}</button>
      <button id="b1" type="button" on:click={inc1}>{toString c1}</button>
      <button id="b2" type="button" on:click={inc2}>{toString c2}</button>
      <button id="b3" type="button" on:click={inc3}>{toString c3}</button>
      <button id="b4" type="button" on:click={inc4}>{toString c4}</button>
      <button id="b5" type="button" on:click={inc5}>{toString c5}</button>
      <button id="b6" type="button" on:click={inc6}>{toString c6}</button>
      <button id="b7" type="button" on:click={inc7}>{toString c7}</button>
      <button id="b8" type="button" on:click={inc8}>{toString c8}</button>
      <button id="b9" type="button" on:click={inc9}>{toString c9}</button>
      <button id="b10" type="button" on:click={inc10}>{toString c10}</button>
      <button id="b11" type="button" on:click={inc11}>{toString c11}</button>
      <button id="b12" type="button" on:click={inc12}>{toString c12}</button>
      <button id="b13" type="button" on:click={inc13}>{toString c13}</button>
      <button id="b14" type="button" on:click={inc14}>{toString c14}</button>
      <button id="b15" type="button" on:click={inc15}>{toString c15}</button>
      <button id="b16" type="button" on:click={inc16}>{toString c16}</button>
      <button id="b17" type="button" on:click={inc17}>{toString c17}</button>
      <button id="b18" type="button" on:click={inc18}>{toString c18}</button>
      <button id="b19" type="button" on:click={inc19}>{toString c19}</button>
      <button id="b20" type="button" on:click={inc20}>{toString c20}</button>
      <button id="b21" type="button" on:click={inc21}>{toString c21}</button>
      <button id="b22" type="button" on:click={inc22}>{toString c22}</button>
      <button id="b23" type="button" on:click={inc23}>{toString c23}</button>
      <button id="b24" type="button" on:click={inc24}>{toString c24}</button>
      <button id="b25" type="button" on:click={inc25}>{toString c25}</button>
      <button id="b26" type="button" on:click={inc26}>{toString c26}</button>
      <button id="b27" type="button" on:click={inc27}>{toString c27}</button>
      <button id="b28" type="button" on:click={inc28}>{toString c28}</button>
      <button id="b29" type="button" on:click={inc29}>{toString c29}</button>
      <button id="b30" type="button" on:click={inc30}>{toString c30}</button>
      <button id="b31" type="button" on:click={inc31}>{toString c31}</button>
      <button id="b32" type="button" on:click={inc32}>{toString c32}</button>
      <button id="b33" type="button" on:click={inc33}>{toString c33}</button>
      <button id="b34" type="button" on:click={inc34}>{toString c34}</button>
      <button id="b35" type="button" on:click={inc35}>{toString c35}</button>
      <button id="b36" type="button" on:click={inc36}>{toString c36}</button>
      <button id="b37" type="button" on:click={inc37}>{toString c37}</button>
      <button id="b38" type="button" on:click={inc38}>{toString c38}</button>
      <button id="b39" type="button" on:click={inc39}>{toString c39}</button>
      <button id="b40" type="button" on:click={inc40}>{toString c40}</button>
      <button id="b41" type="button" on:click={inc41}>{toString c41}</button>
      <button id="b42" type="button" on:click={inc42}>{toString c42}</button>
      <button id="b43" type="button" on:click={inc43}>{toString c43}</button>
      <button id="b44" type="button" on:click={inc44}>{toString c44}</button>
      <button id="b45" type="button" on:click={inc45}>{toString c45}</button>
      <button id="b46" type="button" on:click={inc46}>{toString c46}</button>
      <button id="b47" type="button" on:click={inc47}>{toString c47}</button>
      <button id="b48" type="button" on:click={inc48}>{toString c48}</button>
      <button id="b49" type="button" on:click={inc49}>{toString c49}</button>
      <button id="b50" type="button" on:click={inc50}>{toString c50}</button>
      <button id="b51" type="button" on:click={inc51}>{toString c51}</button>
      <button id="b52" type="button" on:click={inc52}>{toString c52}</button>
      <button id="b53" type="button" on:click={inc53}>{toString c53}</button>
      <button id="b54" type="button" on:click={inc54}>{toString c54}</button>
      <button id="b55" type="button" on:click={inc55}>{toString c55}</button>
      <button id="b56" type="button" on:click={inc56}>{toString c56}</button>
      <button id="b57" type="button" on:click={inc57}>{toString c57}</button>
      <button id="b58" type="button" on:click={inc58}>{toString c58}</button>
      <button id="b59" type="button" on:click={inc59}>{toString c59}</button>
      <button id="b60" type="button" on:click={inc60}>{toString c60}</button>
      <button id="b61" type="button" on:click={inc61}>{toString c61}</button>
      <button id="b62" type="button" on:click={inc62}>{toString c62}</button>
      <button id="b63" type="button" on:click={inc63}>{toString c63}</button>
      <button id="b64" type="button" on:click={inc64}>{toString c64}</button>
      <button id="b65" type="button" on:click={inc65}>{toString c65}</button>
      <button id="b66" type="button" on:click={inc66}>{toString c66}</button>
      <button id="b67" type="button" on:click={inc67}>{toString c67}</button>
      <button id="b68" type="button" on:click={inc68}>{toString c68}</button>
      <button id="b69" type="button" on:click={inc69}>{toString c69}</button>
      <button id="b70" type="button" on:click={inc70}>{toString c70}</button>
      <button id="b71" type="button" on:click={inc71}>{toString c71}</button>
    </div>
  </main>
}

end WideApp

end Examples.Wide
