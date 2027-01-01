import JetConcrete
import JetRefinedLayer
import JetBranchesTable

/-! Length via actual A/(p,t) factors. A statement of volume does not mention
a reading order, pivot, minimum, or potential. Valuations use ord(p) = 1. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m e : ℕ}
open Change

variable [Fintype ι]

namespace Table
variable (B : Table F S ι m)

def HasVolume (k : ι → ℕ) (v : ℝ) : Prop :=
  letI : Module F.A (B.Q k) := Module.compHom _ B.up
  Concrete F (B.Q k) (v + B.denCost k)

theorem volume_unique {k : ι → ℕ} {u v : ℝ} (hu : B.HasVolume k u) (hv : B.HasVolume k v) :
    u = v := by
  let _ : Module F.A (B.Q k) := Module.compHom _ B.up
  exact add_right_cancel (concrete_unique F (M := B.Q k) hu hv)

theorem hasVolume_iff [DecidableEq ι] (k : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = k j)
    (h : B.Attained 0 L) (v : ℝ) : B.HasVolume k v ↔ v = B.cost 0 L := by
  let _ : Module F.A (B.Q k) := Module.compHom _ B.up
  have existsV : B.HasVolume k (B.cost 0 L) :=
    (refined_iff_concrete F (M := B.Q k)).mp (B.refined_quotient B.refined_layer k L hc h)
  exact ⟨fun hv => B.volume_unique hv existsV, fun e => e.symm ▸ existsV⟩

end Table

variable [DecidableEq ι]

theorem base_volume (B : Rows F ι m) (hb : B.Independent)
    (k : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = k j) :
    (baseTable B).HasVolume k (B.cost 0 L) :=
  ((baseTable B).hasVolume_iff k L hc (baseTable_start B hb L) _).mpr
    (baseTable_cost B 0 L).symm

theorem table_count {α : Type} (a : α) (L : List α) (b c : BEq α) [@LawfulBEq α b]
    [@LawfulBEq α c] : @List.count α b a L = @List.count α c a L := by
  have same : b = c := by
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    congr 1
    funext x y
    exact Bool.eq_iff_iff.mpr ((@beq_iff_eq α ⟨b⟩ _ x y).trans (@beq_iff_eq α ⟨c⟩ _ x y).symm)
  rw [same]

theorem branch_volume {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)
    (k : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = k j) (h : C.Attained 0 L) :
    (branchTable C).HasVolume (fun j => k j.1) (C.cost 0 L) := by
  obtain ⟨he,ha⟩ := branchTable_walk C 0 L h
  refine ((branchTable C).hasVolume_iff (fun j => k j.1) (flatList e L) ?_ ha _).mpr he.symm
  intro j
  exact (table_count j (flatList e L) instBEqOfDecidableEq instBEqProd).trans ((flatList_count L j).trans (hc j.1))

#print axioms Table.volume_unique
#print axioms Table.hasVolume_iff
#print axioms base_volume
#print axioms branch_volume
end
end Global366.Jet
