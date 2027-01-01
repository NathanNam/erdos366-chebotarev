import Q58Run
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

variable {ds : List (Node E n)} {r : E → Matrix n n ℂ}

/-- Every denominator in the recursion, before applying its inverse. -/
def Safe (w : n → ℂ) (z : E) : List (Node E n) → Prop
  | [] => True
  | d :: l => Safe w z l ∧
      IsUnit (denom (turned (d.rot z) (run w z l)).X d.C)

theorem regular_run (w : n → ℂ) (hd : ∀ d ∈ ds, Admissible d.rot z) :
    Safe w z ds ∧ Good (run w z ds) ∧ Regular (fun y => run w y ds) z := by
  induction ds with
  | nil =>
    exact ⟨trivial,⟨by simp [run,IsSymm],by simp [run]⟩,
      analyticAt_const,analyticAt_const,analyticAt_const⟩
  | cons d l ih =>
    obtain ⟨hl,hg,hf⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    obtain ⟨hu,hv⟩ := turn_regular (f := fun y => run w y l) hg hf (hd d List.mem_cons_self)
    obtain ⟨hj,hx⟩ := step_regular (f := fun y => turned (d.rot y) (run w y l)) d hu hv
    exact ⟨⟨hl,hj⟩,hx⟩

theorem target_regular (w : n → ℂ) (hd : ∀ d ∈ ds, Admissible d.rot z)
    (hr : Admissible r z) :
    Safe w z ds ∧ Good (target w ds r z) ∧ Regular (target w ds r) z := by
  obtain ⟨hl,hg,hf⟩ := regular_run w hd
  exact ⟨hl,turn_regular (f := fun y => run w y ds) hg hf hr⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem step_score (d : Node E n) {s : Stage n} (hs : Good s) :
    Good (step d s) ∧
      Q (step d s).X (step d s).W = Q s.X s.W + (increment d.C s.X s.W d.h).re := by
  obtain ⟨_,ha,hb,hc⟩ := at_node d.symm hs.1 d.strict hs.2 d.factor s.W d.h
  exact ⟨⟨ha,hb⟩,hc⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem boundary_run (w : n → ℂ) (hd : ∀ d ∈ ds, (d.rot z)ᴴ * d.rot z = 1) :
    Good (run w z ds) ∧
    Q (run w z ds).X (run w z ds).W = (star w ⬝ᵥ w).re + (run w z ds).gain.re := by
  induction ds with
  | nil => simp [run,Good,IsSymm,Q_zero]
  | cons d l ih =>
    obtain ⟨hg,hq⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    have h := rotate hg.1 hg.2 (hd d List.mem_cons_self) (run w z l).W
    have hs : Good (turned (d.rot z) (run w z l)) := ⟨h.1,h.2.1⟩
    obtain ⟨hv,he⟩ := step_score d hs
    refine ⟨hv,he.trans ?_⟩
    simp only [run,step,turned,h.2.2,hq,Complex.add_re,add_assoc]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem boundary_target (w : n → ℂ) (hd : ∀ d ∈ ds, (d.rot z)ᴴ * d.rot z = 1)
    (hr : (r z)ᴴ * r z = 1) :
    Q (target w ds r z).X (target w ds r z).W =
      (star w ⬝ᵥ w).re + (target w ds r z).gain.re := by
  obtain ⟨hg,hq⟩ := boundary_run w hd
  exact (rotate hg.1 hg.2 hr (run w z ds).W).2.2.trans hq

end
end Erdos366.Change
