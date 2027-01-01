import V57Stage
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
open Matrix Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ)
variable (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)
variable {A : ClosedRing (↥(disk ρ))}
variable (ha : ∀ i, Ap A (fun z : disk ρ => z.val i))
include ha

omit [Fintype n] in
theorem row_mat : Mat A (fun z : disk ρ => rotateRow ρ e z.val) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [rotateRow,phases,diagonal_apply_eq]
    exact ap_mul (ap_const _) (ha (e i))
  simp only [rotateRow,phases,diagonal_apply_ne _ h]
  exact ap_const _

variable [CompactSpace (↥(disk ρ))]

theorem loaded_run (s : S) (x : ι → ℂ) :
    InRing A (fun z : disk ρ => run ((tail p) *ᵥ (x ∘ k)) z.val
      (loadNodes (nodes (family ρ l s)) x)) := by
  apply in_run _ _ (fun z : disk ρ => z.val)
  · apply load_rot _ (P := fun r => Mat A (fun z : disk ρ => r z.val))
    intro d hd
    obtain ⟨j,hj⟩ := family_rows ρ l s d hd
    rw [hj]
    exact row_mat ρ j ha
  intro z
  exact load_rot _ (P := fun r => Admissible r z.val) (family_disk ρ l z.val z.property s) x

theorem loaded_target (s : S) (x : ι → ℂ) :
    InRing A (fun z : disk ρ => target ((tail p) *ᵥ (x ∘ k))
      (loadNodes (nodes (family ρ l s)) x) (rotateRow ρ e) z.val) :=
  in_turn (loaded_run ρ l k p ha s x) (row_mat ρ e ha)

theorem score_ap (s : S) (x : ι → ℂ) :
    Ap A (fun z : disk ρ => noisyScore (tail p) k (nodes (family ρ l s))
      (rotateRow ρ e) z.val x) :=
  ap_add (ap_const _) (loaded_target ρ l e k p ha s x).2.2

variable [Fintype S] [DecidableEq ι]

theorem correction_ap : Ap A (fun z : disk ρ => H ρ l e k p z.val) := by
  have hs (s : S) : Ap A (fun z : disk ρ =>
      prodMean fourth (noisyScore (tail p) k (nodes (family ρ l s)) (rotateRow ρ e) z.val)) :=
    ap_mean (A := A) (ι := ι → Fin 4) (a := fun (b : ι → Fin 4) (z : disk ρ) => noisyScore (tail p) k (nodes (family ρ l s))
      (rotateRow ρ e) z.val (fourth ∘ b)) (fun b => score_ap ρ l e k p ha s (fourth ∘ b))
  unfold H correction response
  exact ap_sub (ap_mean (A := A) (ι := S) (a := fun s z =>
    prodMean fourth (noisyScore (tail p) k (nodes (family ρ l s)) (rotateRow ρ e) z.val)) hs)
    (ap_const _)

end
end Erdos366.Phase
