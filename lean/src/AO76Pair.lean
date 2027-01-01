import AO76Tap

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {V : Type} [Fintype V] [Nonempty V]

def world (J K : Sector) (V : Type) [Finite V] [Nonempty V] :=
  (Env.atom J V).prod (Env.atom K V)

def pair (L : PriceModel) (V : Type) [Fintype V] (p q : Plane) : Body L (V × V) :=
  tap L p Prod.fst + tap L q Prod.snd

theorem pair_sep (L : PriceModel) (V : Type) [Fintype V] (p q : Plane) :
    (pair L V p q).Sep := by
  simpa [pair] using (sep_tap (L := L) (X := V) p).prod (sep_tap (L := L) (X := V) q)

theorem pair_cost (L : PriceModel) (V : Type) [Fintype V] [Nonempty V]
    (J K : Sector) (p q : Plane) :
    (pair L V p q).cost (world J K V) =
      J.dot p * Real.log (Fintype.card V) + K.dot q * Real.log (Fintype.card V) := by
  have hp := cost_atom L V J (Finset.singleton_nonempty p)
  have hq := cost_atom L V K (Finset.singleton_nonempty q)
  rw [taps_singleton,Sector.w_singleton,Nat.card_eq_fintype_card] at hp
  rw [taps_singleton,Sector.w_singleton,Nat.card_eq_fintype_card] at hq
  simpa [pair,world,hp,hq] using cost_prod (.atom J V) (.atom K V)
    (sep_tap (L := L) p) (sep_tap (L := L) q)

theorem left_type (J K : Sector) : (world J K V).Typed J Prod.fst :=
  fun _ _ h => h.1 le_rfl

theorem right_type (J K : Sector) : (world J K V).Typed K Prod.snd :=
  fun _ _ h => h.2 le_rfl

end
end Erdos366.Splice
