import Q18Row
import Q18ValBase

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

omit [NumberField E] in
/-- Multiplication in the tilt shifts all input taps by the same factor. -/
theorem factor_taps (a : ι → Fin m → (prism p).R E)
    (F : Coordinates p E m) (u : Fin m → Tilt p) (z : Tilt p)
    (c : Col ((prism p).R E) m) (i : ι) :
    corrected a F (fun j => z * u j) c i =
      cutoff p ((prism p).R E) z * corrected a F u c i := by
  let t := fun j => cutoff p ((prism p).R E) (u j)
  let v := fun j => cutoff p ((prism p).R E) (z * u j)
  let d := cutoff p ((prism p).R E) z
  have h (j) : bracket p (z * u j) = bracket p z * bracket p (u j) := by
    have he := bracket_reduction p _ ((prism p).T.mul_mem (bracket_mem p z) (bracket_mem p (u j)))
    rwa [map_mul,reduction_bracket,reduction_bracket] at he
  have he : taps v c = d • taps t c := by
    funext j
    change v j * c j = d * (t j * c j)
    unfold v d t cutoff
    rw [h,map_mul,mul_assoc]
  change rowMap a (F (taps v c)) i = d * rowMap a (F (taps t c)) i
  rw [he,map_smul,map_smul,Pi.smul_apply,smul_eq_mul]

variable (τ : ι → Layer.Slot p E)

theorem common_log (z : Tilt p) (i : ι) :
    (p.val:ℝ)^(-(τ i).1) *
      (- Real.log ‖(direction τ i (cutoff p ((prism p).R E) z) : ℂ_[p])‖) = nu p z := by
  have h : (direction τ i (cutoff p ((prism p).R E) z) : ℂ_[p]) =
      evalA (prism p) (τ i).1 (bracket p z) :=
    slotEv_incl (prism p) (τ i).1 (τ i).2 (bracket p z)
  rw [h,shift_log,zpow_neg,inv_mul_cancel_left₀ (scale_pos p (τ i).1).ne']

variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι]
    (L M : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))

theorem common_cost (q : ι → ℕ) (d : (prism p).R E) (r : ℝ)
    (hd : ∀ i, direction τ i d ≠ 0)
    (hv : ∀ i, (p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(direction τ i d : ℂ_[p])‖) = r)
    (he : ∀ c i, M c i = d * L c i) (hl : Pivots τ L) (hm : Pivots τ M) :
    (∀ c, requests (parameter τ) L q c = 0 ↔ requests (parameter τ) M q c = 0) ∧
    colength τ M q = colength τ L q + (∑ i, (q i : ℝ)) * r := by
  refine counts_induct (fun k =>
    (∀ c, requests (parameter τ) L k c = 0 ↔ requests (parameter τ) M k c = 0) ∧
    colength τ M k = colength τ L k + (∑ i, (k i : ℝ)) * r) ?_ ?_ q
  · constructor
    · intro c
      rw [req_zero,req_zero]
      simp
    · unfold colength
      rw [measured τ M 0 0 (initial τ M),measured τ L 0 0 (initial τ L)]
      simp
  · rintro k i ⟨eq,ht⟩
    have ha : Adequate τ L M (bump k i) i d := by
      intro c _
      rw [he,sub_self]
      exact dvd_zero _
    have hk (j) (hj : j ≠ i) : k j = bump k i j := by simp [bump,hj]
    have hi : k i < bump k i i := by simp [bump]
    constructor
    · intro c
      by_cases hx : requests (parameter τ) L k c = 0
      · obtain ⟨w,hw⟩ := (req_zero ..).mp hx i
        obtain ⟨y,hy,hy'⟩ := divided_transfer τ L M _ i d ha k hk hi c hx w hw
        rw [next_zero _ _ _ _ i _ hx (regular τ i) (vanishes τ i) _ hw,
          next_zero _ _ _ _ i _ ((eq c).mp hx) (regular τ i) (vanishes τ i) _ hy,
          hy',mul_eq_zero_iff_left (hd i)]
      have drop (A : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))
          (h : requests (parameter τ) A (bump k i) c = 0) :
          requests (parameter τ) A k c = 0 :=
        (congrArg (dropAt (parameter τ) k i) h).trans (map_zero _)
      exact iff_of_false (fun h => hx (drop L h)) (fun h => hx ((eq c).mpr (drop M h)))
    · obtain ⟨w,hw,hw'⟩ := hl.principal k i
      have ht' := principal_transfer τ L M _ i d ha k hk hi eq w hw'
      have hd' : (direction τ i d : ℂ_[p]) ≠ 0 := fun h => hd i (Subtype.ext h)
      have hw0 : (w : ℂ_[p]) ≠ 0 := fun h => hw (Subtype.ext h)
      have hs : (∑ j, (bump k i j : ℝ)) = (∑ j, (k j : ℝ)) + 1 := by
        simp [bump,Finset.sum_add_distrib]
      rw [hm.contribution _ _ _ (mul_ne_zero (hd i) hw) ht', hl.contribution _ _ w hw hw',
        ht, Subring.coe_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hd')
          (norm_ne_zero_iff.mpr hw0),neg_add,mul_add,hv,hs]
      ring

/-- At one frequency a common increase of all tap valuations costs exactly
the sum of orders times that increase, including after clearing field rows. -/
theorem common_shift (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    (hu : ∀ j, u j ≠ 0) (b : ι → Fin m → E) (hb : Independent τ b)
    (z : Tilt p) (hz : z ≠ 0) :
    volume τ q F (fun j => z * u j) b =
      volume τ q F u b + (∑ i, (q i : ℝ)) * nu p z := by
  let B := standard p b
  have hv (j) := mul_ne_zero hz (hu j)
  have hd (i) : direction τ i (cutoff p ((prism p).R E) z) ≠ 0 :=
    taps_ne τ (fun _ : Fin 1 => z) (fun _ => hz) i 0
  have h := (common_cost τ _ _ q _ _ hd (common_log τ z)
    (factor_taps B.lift F u z)
    (cleared_pivots τ F u hu hb B)
    (cleared_pivots τ F _ hv hb B)).2
  change colength τ (corrected B.lift F (fun j => z * u j)) q - _ =
    (colength τ (corrected B.lift F u) q - _) + _
  rw [h]
  ring

end
end Erdos366.Flag
