import Q18ValBase

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E)

/-- Compare each new reading, including all preceding kernel conditions.
The same vector after a diagonal change realizes it for the smaller taps. -/
theorem smaller_taps (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u v : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (h : ∀ j, nu p (u j) ≤ nu p (v j)) (k : ι → ℕ) (i : ι) :
    readings (parameter τ) (direction τ) (corrected a F v) k i ⊆
      readings (parameter τ) (direction τ) (corrected a F u) k i := by
  have ht (j : Fin m) : cutoff p ((prism p).R E) (u j) ∣ cutoff p ((prism p).R E) (v j) :=
    map_dvd (algebraMap (prism p).A ((prism p).R E)) (cutoff_dvd p (hu j) (hv j) (h j))
  choose d hd using ht
  rintro y ⟨x,w,hx,hw,rfl⟩
  let z := fun j => d j * x j
  have he : taps (fun j => cutoff p ((prism p).R E) (u j)) z =
      taps (fun j => cutoff p ((prism p).R E) (v j)) x := by
    funext j
    change cutoff p ((prism p).R E) (u j) * (d j * x j) =
      cutoff p ((prism p).R E) (v j) * x j
    rw [← mul_assoc,hd]
  have eq : corrected a F u z = corrected a F v x := by
    simp only [corrected,shifted,LinearMap.comp_apply,he]
  refine ⟨z,w,?_,by rw [eq,hw],rfl⟩
  exact (req_zero ..).mpr (fun j => by rw [eq]; exact (req_zero ..).mp hx j)

variable [Fintype ι] [DecidableEq ι]

theorem colength_mono (L M : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))
    (hl : Pivots τ L) (hm : Pivots τ M)
    (h : ∀ k i, readings (parameter τ) (direction τ) M k i ⊆
      readings (parameter τ) (direction τ) L k i) (q : ι → ℕ) :
    colength τ L q ≤ colength τ M q := by
  refine counts_induct (fun k => colength τ L k ≤ colength τ M k) ?_ ?_ q
  · unfold colength
    rw [measured τ M 0 0 (initial τ M),measured τ L 0 0 (initial τ L)]
  · intro k i ih
    obtain ⟨z,hz,he⟩ := hl.principal k i
    obtain ⟨w,hw,hf⟩ := hm.principal k i
    rw [hl.contribution k i z hz he, hm.contribution k i w hw hf]
    apply add_le_add ih
    apply mul_le_mul_of_nonneg_left _ (scale_pos p (-(τ i).1)).le
    exact (least_value τ L k i z hz he).2
      ⟨w,h k i ((hf w).mpr (dvd_refl _)),hw,rfl⟩

theorem volume_mono (q : ι → ℕ) (F : Coordinates p E m)
    (b : ι → Fin m → E) (hb : Independent τ b)
    (u v : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (h : ∀ j, nu p (u j) ≤ nu p (v j)) :
    volume τ q F u b ≤ volume τ q F v b := by
  unfold volume adjusted
  exact sub_le_sub
    (colength_mono τ _ _ (cleared_pivots τ F u hu hb (standard p b))
      (cleared_pivots τ F v hv hb (standard p b))
      (smaller_taps τ _ F u v hu hv h) q) le_rfl

end
end Erdos366.Flag
