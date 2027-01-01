import E57Build
import E57TransferNode
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (e : n → ι)
variable (ds : List (Node (ι → ℂ) n))
  (hds : ∀ d ∈ ds, ∃ j, d.rot = rotateRow ρ j)

def core (C : Matrix n n ℂ) (z : ι → ℂ) :=
  middle C (run 0 z ds).X (rotateRow ρ e z)

/-- The three corrections all use a single suffix matrix. -/
def Models (l : n → ℝ) (U L C : Matrix n n ℂ) (σ : R →+* ℂ) (ε : ℝ)
    (A P Q : Matrix n n (MvPolynomial ι R)) : Prop :=
  Within ρ σ ε (Trans e l) (fun z =>
    transmission U L C (core ρ e ds C z) (rotateRow ρ e z) (diagonal (z ∘ e))) A ∧
  Within ρ σ ε (fun k _ => Local e l k) (fun z =>
    direct U C (core ρ e ds C z) (rotateRow ρ e z)) P ∧
  Within ρ σ ε (fun k _ => Local e l k) (fun z =>
    conjugate U (core ρ e ds C z) (rotateRow ρ e z)) Q

include hds in
theorem edge_dense (l : n → ℝ) {U L C : Matrix n n ℂ}
    (hi : Function.Injective l)
    (hu : ∀ k r, U k r ≠ 0 → l k ≤ l r) (hl : ∀ t i, L t i ≠ 0 → l i ≤ l t)
    (hr : ∀ i, (Real.exp (ρ (e i)) : ℂ) = U i i * L i i)
    (hc : ‖C‖ < 1) (σ : R →+* ℂ) (hd : DenseRange σ) {ε : ℝ} (he : 0 < ε) :
    ∃ A P Q, Models ρ e ds l U L C σ ε A P Q := by
  let : CompactSpace (↥(disk ρ)) := isCompact_iff_compactSpace.mp (disk_compact ρ)
  have hdiag (i : n) : U i i * scale ρ e i * L i i = 1 := by
    rw [scale,mul_right_comm,← hr]
    exact mul_inv_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne')
  have hb : Mat (polyRing (disk ρ) σ hd) (fun z => core ρ e ds C z.val) :=
    middle_run ρ e hd ds hds hc
  obtain ⟨A,hA⟩ := build_A ρ e l hd hu hl hi hdiag (B := core ρ e ds C) hb C he
  obtain ⟨P,hP⟩ := build_P ρ e l hd hu (B := core ρ e ds C) hb C he
  obtain ⟨Q,hQ⟩ := build_Q ρ e l hd hu (B := core ρ e ds C) hb he
  exact ⟨A,P,Q,hA,hP,hQ⟩

include hds in
theorem rows_same {ds' : List (Node (ι → ℂ) n)} (hs : Same ds' ds)
    {z : ι → ℂ} (hz : z ∈ disk ρ) :
    ∀ d ∈ ds', Admissible d.rot z := by
  have h := rows_ok ρ ds hds hz
  clear hds
  unfold Same at hs
  induction hs with
  | nil => simp
  | cons ht _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hm
    · rw [ht.1]
      exact h _ List.mem_cons_self
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) d hm
end
end Erdos366.Edge
