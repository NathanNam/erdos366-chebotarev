import BlockCore
import BlockSum

/-! The entries inside the tied block are fixed, not just its rank. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {I J P K : Type} [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [Fintype P] [LinearOrder P] [Field K] {σ : K →+* ℂ}
  {M : I → Matrix J J K} {q o : I → J → ℕ}
  (p : P ≃ J × I) (D : ∀ i, Cert (M i) (q i) (o i) σ)

theorem pack_lead (r s : P) (h : (p r).1 ≤ (p s).1) :
    (pack p (fun i => (D i).C) * pack p M) r s = if r = s then 1 else 0 := by
  rw [pack_mul,pack_apply]
  by_cases hi : (p r).2 = (p s).2
  · rw [ite_eq_left hi,(D _).lead _ _ h]
    by_cases hj : (p r).1 = (p s).1
    · rw [ite_eq_left hj,ite_eq_left (p.injective (Prod.ext hj hi))]
    · rw [ite_eq_right hj,ite_eq_right (ne_of_apply_ne (fun z => (p z).1) hj)]
  · rw [ite_eq_right hi,ite_eq_right (ne_of_apply_ne (fun z => (p z).2) hi)]

def combine (hm : ∀ r s, r ≤ s → (p r).1 ≤ (p s).1) :
    Cert (pack p M) (gather p q) (gather p o) σ where
  e := permute p (fun i => (D i).e)
  C := pack p (fun i => (D i).C)
  orders r := by
    simp only [gather,permute_apply]
    exact (D _).orders _
  support r s h := by
    rw [pack_apply]
    split
    · next he =>
      unfold gather at h
      rw [← he] at h
      exact (D _).support _ _ h
    · rfl
  built k := by
    rw [cut_pack]
    exact (Built.family _ (fun i => (D i).built k)).reorder _ _
  lead r s h := pack_lead p D r s (hm r s h)

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms pack_lead
#print axioms combine
