import CoverStepDegree

/-! A common square-root sign for all four fibres of the signed cover.
This gives a bound independent of the quartic discriminant. -/
namespace Global366.Mark24
open Polynomial Read366 Finset Cover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {A : ℤ} {E : Type} [Field E] [NumberField E] {Z u : E}

def signAt (v : E) : E := ((v^6)^2+18*v^6-27)/(8*v^9)

theorem sign_square (hu : FullPoly (A:E) u=0) : (signAt u)^2=(A:E)+1 := by
  have hu0 : u≠0 := by intro h; rw [h] at hu; norm_num [FullPoly] at hu
  unfold signAt
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num : (8:E)≠0) (pow_ne_zero 9 hu0)))]
  unfold FullPoly at hu
  linear_combination hu

def signRoots (A : ℤ) (E : Type) [Field E] :=
  (X^2-C ((A:E)+1) : E[X]).roots.toFinset
def cubeRoots (E : Type) [Field E] := (X^3-1 : E[X]).roots.toFinset

theorem sign_count (A : ℤ) (E : Type) [Field E] : (signRoots A E).card ≤ 2 := by
  refine le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans ?_)
  compute_degree!

theorem cube_count (E : Type) [Field E] : (cubeRoots E).card ≤ 3 := by
  refine le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans ?_)
  compute_degree!

def signImage (hu : FullPoly (A:E) u=0) (σ : E ≃ₐ[ℚ] E) : ↥(signRoots A E) :=
  ⟨σ (signAt u),by
    have hp := (monic_X_pow_sub_C ((A:E)+1) (n:=2) (by decide)).ne_zero
    rw [signRoots,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    simp [← map_pow,sign_square hu]⟩

def cubePhase (σ : E ≃ₐ[ℚ] E) (x : ↥(fibres A E)) : ↥(cubeRoots E) :=
  ⟨(phase σ x).val^2,by
    have hp : (X^3-1 : E[X]) ≠ 0 := by
      intro h
      have hh := congrArg (eval (0:E)) h
      norm_num at hh
    rw [cubeRoots,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    simp only [eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero,← pow_mul]
    exact (mem6 E _).mp (phase σ x).property⟩

def smallCode (hu : FullPoly (A:E) u=0) (hz : Z^2+Z+1=0)
    (T : Finset ↥(fibres A E)) (σ : E ≃ₐ[ℚ] E) :
    ↥(roots2 E) × ↥(signRoots A E) × Equiv.Perm ↥(fibres A E) × (↥T → ↥(cubeRoots E)) :=
  (⟨σ Z,(mem2 E _).mpr (by simpa using congrArg σ hz)⟩, signImage hu σ, fibrePerm A σ,
    fun t => cubePhase σ t.val)

theorem small_count {T : Finset ↥(fibres A E)} (ht : T.card ≤ 3) :
    Nat.card (↥(roots2 E) × ↥(signRoots A E) × Equiv.Perm ↥(fibres A E) × (↥T → ↥(cubeRoots E))) ≤ 2592 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe]
  exact Nat.mul_le_mul (roots2_card E) (Nat.mul_le_mul (sign_count A E) (Nat.mul_le_mul
    (Nat.factorial_le (fibres_card A E))
    ((Nat.pow_le_pow_left (cube_count E) _).trans (Nat.pow_le_pow_right (by decide) ht))))

theorem cover_field_2592 [IsGalois ℚ E] (ha : A ≤ -(2^60)) (hK : InCoverField A E)
    (hu : FullPoly (A:E) u=0) (hz : Z^2+Z+1=0) :
    Module.finrank ℚ E ≤ 2592 := by
  obtain ⟨T,ht,he⟩ := three_lifts hK hz
  have hinj : Function.Injective (smallCode hu hz T) := by
    intro σ τ h
    have hZ : σ Z = τ Z := congrArg (fun c => c.1.val) h
    have hd : σ (signAt u) = τ (signAt u) := congrArg (fun c => c.2.1.val) h
    have hp : fibrePerm A σ = fibrePerm A τ := congrArg (fun c => c.2.2.1) h
    have hc : (fun t : ↥T => cubePhase σ t.val) = fun t : ↥T => cubePhase τ t.val :=
      congrArg (fun c => c.2.2.2) h
    apply he σ τ hZ
    intro x hx
    have hh := congrArg Subtype.val (congrFun hc ⟨x,hx⟩)
    change (σ (lift x) / lift (fibrePerm A σ x))^2 = (τ (lift x) / lift (fibrePerm A τ x))^2 at hh
    rw [hp,div_pow,div_pow,div_left_inj' (pow_ne_zero _ (lift_ne _))] at hh
    have hv := (mem24 A E _).mp (lift_mem x)
    have hs : σ (signAt (lift x)) = τ (signAt (lift x)) := by
      have hs' : signAt (lift x) ^ 2 = signAt u ^ 2 := (sign_square hv).trans (sign_square hu).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with h₀|h₀ <;> simp [h₀,hd]
    have hn : signAt (lift x) ≠ 0 := by
      intro h₀
      have h₁ := sign_square hv
      rw [h₀,zero_pow (by decide)] at h₁
      exact (show (0:ℤ) ≠ A+1 by omega) (by exact_mod_cast h₁)
    have relation : signAt (lift x) * (8*(lift x)^8) * lift x =
        ((lift x)^6)^2+18*(lift x)^6-27 := by
      unfold signAt
      have hne := lift_ne x
      field_simp
    have e₈ : σ (lift x)^8 = τ (lift x)^8 := by
      rw [show 8 = 2*4 by decide, pow_mul,pow_mul,hh]
    have e₆ : σ (lift x)^6 = τ (lift x)^6 := by
      rw [show 6 = 2*3 by decide, pow_mul,pow_mul,hh]
    have hσ := congrArg σ relation
    have hτ := congrArg τ relation
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,hs,e₈,e₆] at hσ hτ
    exact mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero τ).mpr hn)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ((_root_.map_ne_zero τ).mpr (lift_ne x)))))
      (hσ.trans hτ.symm)
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_le_card_of_injective _ hinj).trans (small_count ht)

end
end Global366.Mark24
#print axioms Global366.Mark24.sign_square
#print axioms Global366.Mark24.cover_field_2592
