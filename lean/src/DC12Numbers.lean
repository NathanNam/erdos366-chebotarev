import DC12Pools

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
variable {σ : Type} [Fintype σ] {C : ℝ} {k e m : ℕ}
  {P : Pair β E → σ → List (Entry β E)} {D : Pair β E → ℕ → ℝ}
  {n : σ → ℕ} {T : σ → ℝ} {J : List (Pair β E)} {b c : Pair β E × Piece}

def number (J : List (Pair β E)) (P : Pair β E → σ → List (Entry β E))
    (D : Pair β E → ℕ → ℝ) (e k : ℕ) (b : Pair β E × Piece) :=
  code J (cap P) (used0 P D) e b.1 (rank P D e k b)

theorem number_iff (all : ∀ i, i ∈ J) (he : 0 < e) (hm : m ≤ k) :
    number J P D e k b < budget J P e m ↔ b ∈ active P D e m := by
  rw [number,budget_eq,code_iff (all _) he (used0_le P D _),rank_iff he hm]

theorem number_lt (all : ∀ i, i ∈ J) (he : 0 < e) (hb : b ∈ active P D e k) :
    number J P D e k b < budget J P e k :=
  (number_iff all he le_rfl).mpr hb

theorem number_eq (all : ∀ i, i ∈ J) (he : 0 < e) (hb : b ∈ active P D e k)
    (hc : c ∈ active P D e k) (eq : number J P D e k b = number J P D e k c) : b=c := by
  obtain ⟨x,y⟩ := code_eq (all b.1) (all c.1) he (used0_le P D) eq
  exact rank_unique hb hc x y

theorem number_run (J : List (Pair β E)) {g r : ℕ} (hr : r < e)
    (eq : rank P D e k b = used0 P D b.1 + g*e+r) :
    number J P D e k b = budget J P e g + offset (fun _ => e) b.1 J + r := by
  rw [number,eq,code_run J _ _ _ g hr,budget_eq]

end
end Erdos366.GroupOrder
