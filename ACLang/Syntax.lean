/-
# The grammar

Each declaration is a command, and a specification is a Lean file that says `open AcSpec`.

| command | declares |
|---|---|
| `resource N where …` | a machine: interfaces, state, rules |
| `resource N := M with …` | `M`, with some rules replaced |
| `resource N := π on [ … ]` | a system: the protocol `π` run on the resources it assumes |
| `scheme S where …` | a primitive's types and algorithms |
| `protocol π where …` | what `π` assumes and builds, and one converter per party |
| `protocol p := pipeline` | a protocol assembled from claims |
| `blocking b for E of R := …` | what stands in for `R`'s adversary when nobody attacks |
| `assumption a : eps := X ~[eps] Y` | the name of the error between two resources |
| `claim c : R -[ π, e ]-> T against … where …` | `π` builds `T` from `R`, against an adversary model |

**The language reserves as few words as it can.** The commands' heads are keywords only at the start
of a command; the words that begin an item or a statement (`state`, `rule`, `reply`, …) only there;
the words inside a declaration (`via`, `of`, `skip`, …) only where they stand. What stays reserved
is the expression notation (`ACLang.Expr`), `requires`, and a claim's `against` and `available`.
-/
import ACLang.Expr

namespace AcSpec

open Lean Parser

/-! ## Terms that stop before `do` -/

/-- A term, at most an argument, before `do`: a rule's payload pattern. -/
@[run_parser_attribute_hooks] def argBeforeDo : Parser := withForbidden "do" (termParser maxPrec)

/-- A term before `do`: a rule's guard. -/
@[run_parser_attribute_hooks] def termBeforeDo : Parser := withForbidden "do" termParser

/-! ## Commands' heads: keywords at the start of a command, names everywhere else -/

/-- The non-reserved keyword `resource`. -/
def kwResource : ParserDescr := .nonReservedSymbol "resource" true
/-- The non-reserved keyword `protocol`. -/
def kwProtocol : ParserDescr := .nonReservedSymbol "protocol" true
/-- The non-reserved keyword `blocking`. -/
def kwBlocking : ParserDescr := .nonReservedSymbol "blocking" true
/-- The non-reserved keyword `claim`. -/
def kwClaim : ParserDescr := .nonReservedSymbol "claim" true
/-- The non-reserved keyword `assumption`. -/
def kwAssumption : ParserDescr := .nonReservedSymbol "assumption" true
/-- The non-reserved keyword `scheme`. -/
def kwScheme : ParserDescr := .nonReservedSymbol "scheme" true

/-! ## Bodies -/

/-- A question at a port, `Tag T => Reply U`; the payloads are optional. -/
declare_syntax_cat acQuestion
/-- The question `Tag T => Reply U`. -/
scoped syntax (name := question)
  withPosition(ident (colGt term:max)? unicode(" ⇒ ", " => ") ident (colGt term:max)?) : acQuestion

/-- A statement of a rule or handler. -/
declare_syntax_cat acStmt (behavior := symbol)
/-- A body: statements, one per line, aligned. -/
declare_syntax_cat acBody
/-- A body: its statements. -/
scoped syntax (name := body) many1Indent(acStmt) : acBody

/-- `reply R e`: answer with the reply `R`, carrying `e` if it has a payload. -/
scoped syntax (name := sReply) "reply " ident (colGt term:max)? : acStmt
/-- `let p := e`: a pure local. -/
scoped syntax (name := sLet) "let " term:max " := " term : acStmt
/-- `when c: body`: if `c` holds, run `body`; otherwise go on. -/
scoped syntax (name := sWhen) "when " (atomic(acMem) <|> term) " : " acBody : acStmt
/-- `for x in xs: body`: run `body` for each `x`. -/
scoped syntax (name := sFor) "for " ident " in " term " : " acBody : acStmt
/-- `x <-$ d`: draw `x` from `d`, a uniform draw or a randomised algorithm. -/
scoped syntax (name := sSample) term:max unicode(" ←$ ", " <-$ ") term : acStmt
/-- `x <- c`: bind the answer of the question or algorithm `c` (`using` names the component that answers). -/
scoped syntax (name := sBind) term:max unicode(" ← ", " <- ") term (" using " ident)? : acStmt
/-- `x := e`: assign a state field. -/
scoped syntax (name := sAssign) ident " := " term : acStmt
/-- `c a`: ask the question `c`, with payload `a`, and discard its answer. -/
scoped syntax (name := sCall) ident (colGt term:max)? : acStmt
/-- `drop q`: discard quantum data, explicitly. -/
scoped syntax (name := sDrop) "drop " ident : acStmt

/-! ## Resources -/

/-- A rule's trigger: the question it answers, a guard, and a body. -/
declare_syntax_cat acTrigger (behavior := symbol)
/-- `on Tag p requires g do body`: the question a rule answers, its guard and its body. -/
scoped syntax (name := trigger)
  "on " ident (colGt argBeforeDo)? (" requires " termBeforeDo)? " do " acBody : acTrigger

/-- An item of a resource, converter, simulator or reduction. -/
declare_syntax_cat acItem (behavior := symbol)
/-- `interface F : Q`: a face with one question. -/
scoped syntax (name := ifaceOne) "interface " ident " : " acQuestion : acItem
/-- `interface F` and its questions, one per line. -/
scoped syntax (name := ifaceMany) "interface " ident (colGt many1Indent(acQuestion))? : acItem
/-- `state x : T := e`: a state field starting at `e`. -/
scoped syntax (name := stateDef) "state " term:max " : " term " := " term : acItem
/-- `state x : T <-$ d`: a state field drawn when the resource is prepared. -/
scoped syntax (name := stateDraw) "state " term:max " : " term unicode(" ←$ ", " <-$ ") term : acItem
/-- `rule r (i in {A, B}): on …`: a rule, at the listed faces. -/
scoped syntax (name := rule)
  "rule " ident (" (" ident " in " "{" ident,* "}" ")")? " : " acTrigger : acItem
/-- A handler: the outside question it answers, and a body. -/
scoped syntax (name := handler) "on " ident (colGt term:max)? unicode(" ⇒ ", " => ") acBody : acItem
/-- A reusable state-updating helper inside a converter or simulator. -/
scoped syntax (name := helperDecl) "helper " ident " := " acBody : acItem
/-- What a party does once corrupted: `passive` (it reports to the adversary), `active` (the
adversary drives it), or handlers of its own on an adversary face. -/
scoped syntax (name := corruptPreset) "corrupted" ": " (&"passive" <|> &"active") : acItem
/-- `corrupted:` and items: a party's own adversary face and handlers. -/
scoped syntax (name := corruptCustom) "corrupted" ":" many1Indent(acItem) : acItem

/-- **`resource N where …`**: a machine with ports. -/
scoped syntax (name := acResource)
  kwResource ident (ppSpace bracketedBinder)* " where" many1Indent(acItem) : command

/-- **`resource N := M with …`**: `M`, with the named rules replaced. -/
scoped syntax (name := acResourceWith) kwResource ident " := " ident " with" many1Indent(acItem) :
  command

/-- A docstring before a `resource` command: `/-- … -/ resource N where …` documents `N`. The same
syntax with `docComment` in front, so the commands' own node indices do not shift. -/
scoped syntax (name := docResource) docComment kwResource ident (ppSpace bracketedBinder)* " where"
  many1Indent(acItem) : command
/-- `/-- … -/ resource N := M with …`. -/
scoped syntax (name := docResourceWith) docComment kwResource ident " := " ident " with"
  many1Indent(acItem) : command

/-! ## Resource expressions -/

/-- A component of a bundle, `name : Resource args`. -/
declare_syntax_cat acComp
/-- A component `name : Resource args`. -/
scoped syntax (name := comp) ident " : " term : acComp
/-- Components grouped: `[ [a : X, b : Y], c : Z ]`. -/
scoped syntax (name := nested) "[" acComp,+ "]" : acComp
/-- A bundle, `n` times side by side: `name : [ a : X, b : Y ] ^ n`. -/
scoped syntax (name := nestedPow) ident " : " "[" acComp,+ "]" " ^ " term:max : acComp

/-- A resource, or a bundle `[ a : R, b : S, … ]` side by side. -/
declare_syntax_cat acRes
/-- A bundle `[ a : R, b : S ]`. -/
scoped syntax (name := bundle) "[" acComp,+ "]" : acRes
/-- A single resource. -/
scoped syntax (name := single) term : acRes

/-- **`resource N := π on [ … ]`**: a system, the protocol `π` run on what it assumes. -/
scoped syntax (name := acSystem) kwResource ident " := " ident &" on " acRes : command
/-- `/-- … -/ resource N := π on [ … ]`. -/
scoped syntax (name := docSystem) docComment kwResource ident " := " ident &" on " acRes : command

/-! ## Schemes -/

/-- An algorithm of a scheme, `name : A -> … -> T` (`T` may be `random T'`), and optionally the
questions it asks. -/
declare_syntax_cat acAlg
/-- An algorithm `name : A -> T`, perhaps asking a question. -/
scoped syntax (name := alg)
  ident " : " term (", " &"asking " ident " : " term unicode(" ⇒ ", " => ") term)? : acAlg

/-- The types of a scheme, and optionally a hash. -/
declare_syntax_cat acTypes (behavior := symbol)
/-- The types of a scheme, and optionally a hash between two of them. -/
scoped syntax (name := typesDecl)
  "types " ident+ (", " "and " &"a " &"hash " &"from " ident &" to " ident)? : acTypes

/-- **`scheme S where …`**: a primitive's types and algorithms. -/
scoped syntax (name := acScheme) kwScheme ident " where" ppIndent(acTypes) many1Indent(acAlg) :
  command

/-- **`scheme S`**: bring a scheme declared elsewhere into scope. -/
scoped syntax (name := acSchemeUse) kwScheme ident : command

/-! ## Protocols and blocking -/

/-- An item of a protocol. -/
declare_syntax_cat acProtoItem (behavior := symbol)
/-- `assumes c`: a resource the protocol assumes. -/
scoped syntax (name := assumes) "assumes " acComp : acProtoItem
/-- `builds c`: the resource the protocol builds. -/
scoped syntax (name := builds) "builds " acComp : acProtoItem
/-- `converter c at P := …`: the converter of party `P`. -/
scoped syntax (name := convDecl) "converter " ident " at " ident " :=" many1Indent(acItem) :
  acProtoItem

/-- **`protocol π where …`**: what `π` assumes and builds, and one converter per party. -/
scoped syntax (name := acProtocol) kwProtocol ident " where" many1Indent(acProtoItem) : command

/-- **`blocking b for E of R := …`**: what stands in for `R`'s adversary when nobody attacks. -/
scoped syntax (name := acBlocking) kwBlocking ident (ppSpace bracketedBinder)* " for " ident
  &" of " acRes " :=" many1Indent(acItem) : command

/-- **`blocking b for E of R := skip`**: when nobody attacks, nobody asks `R`'s adversarial face
anything. -/
scoped syntax (name := acBlockingSkip) kwBlocking ident (ppSpace bracketedBinder)* " for " ident
  &" of " acRes " := " &"skip" : command

/-! ## Assumptions and claims -/

/-- **`assumption a : eps := X ~[eps] Y`**: names the error between two resources. -/
scoped syntax (name := acAssumption) kwAssumption ident " : " ident " := " term:51
  unicode(" ≈[", " ~[") ident "] " term:51 : command

/-- A claim's error: `0`, an assumption's error through a reduction (`eps via ρ`), or a number
`(e)`. -/
declare_syntax_cat acErr
/-- The error `0`. -/
scoped syntax (name := errZero) num : acErr
/-- An error through a reduction, `eps via ρ`. -/
scoped syntax (name := errVia) ident &" via " ident : acErr
/-- A numeric error `(e)`. -/
scoped syntax (name := errConst) "(" term ")" : acErr

/-- Who may be corrupted: an adversary structure `Z` (a set of sets of parties, e.g.
`{ {}, {A}, {B} }`), corrupted adaptively, statically, or under UC-adaptive security. -/
declare_syntax_cat acAdv (behavior := symbol)
/-- `adaptive Z`: adaptive corruption within the structure `Z`. -/
scoped syntax (name := advAdaptive) &"adaptive " term:max : acAdv
/-- `static Z`: static corruption within the structure `Z`. -/
scoped syntax (name := advStatic) &"static " term:max : acAdv
/-- `uc Z`: UC-adaptive security within the structure `Z`. -/
scoped syntax (name := advUC) &"uc " term:max : acAdv

/-- What a claim's `where` block declares. -/
declare_syntax_cat acClaimItem (behavior := symbol)
/-- **`simulator s for X := …`**: the simulator, for the honest set `X`; `for X` is omitted when
nobody is corrupted. -/
scoped syntax (name := simDecl)
  "simulator " ident (&" for " ident)? (&" uses " acRes)? " :=" many1Indent(acItem) : acClaimItem
/-- `simulator s := skip`: the simulator that does nothing. -/
scoped syntax (name := simSkip) "simulator " ident (&" for " ident)? " := " &"skip" : acClaimItem
/-- **`reduction ρ to R := …`**: the reduction an error `eps via ρ` names. -/
scoped syntax (name := redDecl) "reduction " ident &" to " acRes " :=" many1Indent(acItem) :
  acClaimItem
/-- **`ideal for X := R`**: the ideal world for the honest set `X`, where the derived one will not
do. -/
scoped syntax (name := idealDecl) "ideal" &" for " ident " := " acRes : acClaimItem

/-- **`claim c : R -[ π, e ]-> T against … where …`**: from `R`, `π` builds `T`, within `e`.
(`--` begins a comment in Lean, so the arrow has one dash.) -/
scoped syntax (name := acClaim) kwClaim ident " :" ppIndent(acRes " -[ " ident ", " acErr
  unicode(" ]→ ", " ]-> ") acComp (" against " acAdv)? (" available " &"within " acErr)?)
  " where" many1Indent(acClaimItem) : command

/-! ## Pipelines -/

/-- What a pipeline step applies to: one component, or several. -/
declare_syntax_cat acOn
/-- One component. -/
scoped syntax (name := onOne) ident : acOn
/-- Several components, `[a, b]`. -/
scoped syntax (name := onMany) "[" ident,+ "]" : acOn

/-- A step: a claim, perhaps `t` times side by side, perhaps on some components only. -/
declare_syntax_cat acStep
/-- A step: a claim `c`, `c ^ n`, or `c on a`. -/
scoped syntax (name := step) ident (" ^ " term:max)? (&" on " acOn)? : acStep

/-- A pipeline: steps in sequence (`;`), side by side (`‖`), with components renamed (`with`). -/
declare_syntax_cat acPipe
/-- A pipeline of one step. -/
scoped syntax:max (name := pStep) acStep : acPipe
/-- `a ‖ b`: two steps side by side. -/
scoped syntax:30 (name := pPar) acStep (unicode(" ‖ ", " || ") <|> " ⊗ ") acStep : acPipe
/-- `a ; b`: `a`, then `b`. -/
scoped syntax:20 (name := pSeq) acPipe:20 " ; " acPipe:21 : acPipe
/-- `p with a := b`: the component `a` of `p`, named `b`. -/
scoped syntax:25 (name := pWith) acPipe:25 " with " ident " := " ident : acPipe

/-- **`protocol p := pipeline`**: a protocol assembled from claims. -/
scoped syntax (name := acProtocolPipe) kwProtocol ident " := " acPipe : command

/-- **`claim c : R -[ p ]-> T against …`**, for a pipeline `p`: its error and simulator are
derived, so it has no `where` block. -/
scoped syntax (name := acClaimPipe) kwClaim ident " :" ppIndent(acRes " -[ " ident
  unicode(" ]→ ", " ]-> ") acComp (" against " acAdv)?) : command

end AcSpec
