/-
# Converters side by side, regrouped

A protocol is its parties' converters side by side, their ports regrouped by relays. When each
party's converter is itself a converter `Kₚ` on part of its ports, beside the rest `Lₚ`, the whole is
the converters `Kₚ` side by side beside all the `Lₚ`, regrouped (`Unzips.par`). That is how a
converter on the parties' honest ports alone is pulled out of a protocol (`ACLang.Adaptive.Takeover`).

`Unzips β K L u u'` says `β` is `K` beside `L`, up to the relays `u`, `u'`. Relays only move ports, so
the regrouping is checked port by port (`Unzips.congr`).
-/
import AC.Security.Defs

universe v u

namespace ACLang

open CategoryTheory MonoidalCategory AC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q X Y L P' Q' X' Y' L' : Interface C}

/-- `β` is `K` beside `L`, its ports regrouped by `u` and `u'`. -/
def Unzips (β : Converter P Q) (K : Converter X Y) (L : Interface C) (u : Relabel P (X ⊕ᵢ L))
    (u' : Relabel (Y ⊕ᵢ L) Q) : Prop :=
  β ≈ (Converter.relay u).comp ((K.parL L).comp (Converter.relay u'))

end ACLang
