import DB12Active

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases
open Erdos366.UniformStep (width Fits)
variable {β E : Type} [Field E] [NumberField E] {H : ℕ}
variable {σ : Type} [Fintype σ] {C : ℝ} {k e : ℕ}
  {P : Pair β E → σ → List (Entry β E)} {D : Pair β E → ℕ → ℝ}
  {n : σ → ℕ} {T : σ → ℝ} {a : Pair β E × Piece → Fin H}

def inventory (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (D : Pair β E → ℕ → ℝ) (e k : ℕ) :=
  J.flatMap fun i => (pool left width (P i) (D i) e k).map (Prod.mk i)

theorem mem_inventory {J : List (Pair β E)} (all : ∀ i, i ∈ J) :
    ∀ b ∈ active P D e k, b ∈ inventory J P D e k := by
  rintro ⟨i,b⟩ h
  exact List.mem_flatMap.mpr ⟨i,all i,List.mem_map.mpr ⟨b,h,rfl⟩⟩

/-- Fixed allowance, independent of the actual periods. -/
def budget (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E)) (e k : ℕ) :=
  (J.map (fun i => (∑ s, (P i s).length)+1+k*e)).sum

theorem inventory_length (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (D : Pair β E → ℕ → ℝ) {e : ℕ} (he : 0 < e) (k : ℕ) :
    (inventory J P D e k).length ≤ budget J P e k := by
  induction J with
  | nil => simp [inventory,budget]
  | cons i js ih =>
    unfold inventory budget at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (pool_size left width (P i) (D i) he k) ih

end
end Erdos366.CommonCuts
