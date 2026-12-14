import Shief.Json

/-! HTTP requests and responses and the page location, as plain data (`fetch`, `getLocation` in `Shief/Std.lean`). -/

namespace Shief

structure Header where
  name  : String
  value : String
  deriving Inhabited, BEq

structure Request where
  url         : String
  method      : String := "GET"
  body        : String := ""
  contentType : String := ""
  headers     : Array Header := #[]
  deriving Inhabited

def Request.get (url : String) : Request := { url }

def Request.post (url body : String) (contentType := "text/plain; charset=utf-8") : Request :=
  { url, method := "POST", body, contentType }

def Request.jsonPost (url : String) (payload : Json) : Request :=
  { url, method := "POST", body := payload.render, contentType := "application/json" }

def Request.withHeader (req : Request) (name value : String) : Request :=
  { req with headers := req.headers.push { name, value } }

def Request.withBearer (req : Request) (token : String) : Request :=
  req.withHeader "Authorization" ("Bearer " ++ token)

structure Response where
  -- status 0: request failed (`body` is the error message)
  status  : UInt32
  body    : String
  headers : Array Header := #[]
  deriving Inhabited

def Response.ok (r : Response) : Bool := r.status >= 200 && r.status < 300

def Response.header? (r : Response) (name : String) : Option String :=
  let target := name.toLower
  (r.headers.find? (fun h => h.name.toLower == target)).map (·.value)

def Response.json (r : Response) : Except String Json := Json.parse r.body

structure Location where
  pathname : String := "/"
  search   : String := ""
  hash     : String := ""
  deriving Inhabited, BEq

namespace Location

def segments (loc : Location) : Array String :=
  ((loc.pathname.splitOn "/").filter (!·.isEmpty)).toArray

def queryParam? (loc : Location) (key : String) : Option String :=
  let q := if loc.search.startsWith "?" then (loc.search.drop 1).toString else loc.search
  let pairs := q.splitOn "&"
  pairs.findSome? fun p =>
    match p.splitOn "=" with
    | [k, v] => if k == key then some v else none
    | [k] => if k == key then some "" else none
    | _ => none

end Location

end Shief
