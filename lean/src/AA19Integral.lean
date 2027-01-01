import AA19Orders

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}

variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool) (c : ℝ → γ)

/-- No assumption of integrability on the assembled integrand. -/
theorem integrate (hc : ∀ y, MeasurableSet {u | c u = y})
    (f : ℝ → ℝ) (g : Cell A pad γ → ℝ → ℝ)
    (hi : ∀ i, IntegrableOn (g i) (piece c i))
    (he : ∀ i, EqOn f (g i) (piece c i)) :
    IntegrableOn f (base p) ∧ (∫ u in base p, f u) = ∑ i, ∫ u in piece c i, g i u := by
  have hm (i : Cell A pad γ) := (band_piece hc i).measurable
  have hf (i : Cell A pad γ) : IntegrableOn f (piece c i) :=
    (hi i).congr_fun (he i).symm (hm i)
  rw [← cover c A pad]
  constructor
  · simpa only [Finset.mem_univ,iUnion_true] using
      ((integrableOn_finset_iUnion (s := Finset.univ) (t := fun i : Cell A pad γ => piece c i)).mpr (fun i _ => hf i))
  · rw [integral_iUnion_fintype hm (fun _ _ h => disjoint_pieces c h) hf]
    exact Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (hm i) (he i)

theorem pattern_finite {u : ℝ} (hu : u ∈ base p) : (pattern A u).Finite :=
  val_finite (A := A) (pad := false) (γ := Unit) ⟨_,(),Or.inl ⟨u,hu,rfl⟩⟩

theorem weight_integral (hc : ∀ y, MeasurableSet {u | c u = y}) (q : β → ℕ) :
    let f := fun u => if h : u ∈ base p then
      let := (pattern_finite A h).fintype
      (∑ z : pattern A u, (q z.val.2:ℝ)) / u^2 else 0
    IntegrableOn f (base p) ∧ (∫ u in base p, f u) =
      ∑ i : Cell A pad γ, (∑ z : i.val, (q z.val.2:ℝ)) * Columns.width (piece c i) := by
  intro f
  let g := fun (i : Cell A pad γ) (u : ℝ) => (∑ z : i.val, (q z.val.2:ℝ)) / u^2
  have hi (i) : IntegrableOn (g i) (piece c i) :=
    Bands.band_integrable (band_piece hc i) _ continuous_const
  have he (i : Cell A pad γ) : EqOn f (g i) (piece c i) := by
    intro u hu
    dsimp only [f,g]
    rw [dite_eq_left hu.1.1]
    have hv : pattern A u = i.val := hu.1.2
    have hh (s t : Set (ℤ × β)) [hs : Fintype s] [ht : Fintype t] (e : s = t) :
        (∑ z : s, (q z.val.2:ℝ)) = ∑ z : t, (q z.val.2:ℝ) := by
      subst t
      cases Subsingleton.elim hs ht
      rfl
    exact congrArg (fun a => a / u^2) (@hh _ _ (pattern_finite A hu.1.1).fintype _ hv)
  obtain ⟨h₁,h₂⟩ := integrate A pad c hc f g hi he
  refine ⟨h₁,h₂.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  simp only [g,Bands.width_eq (band_piece hc i),← integral_const_mul,mul_one_div]

end
end Erdos366.Cells
