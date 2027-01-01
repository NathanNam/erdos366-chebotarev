import SK186FillReduce
import SK186FillAction

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

variable (M : Matrix (Fin N) A (𝓞 E)) (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (U : Matrix (Fin N) B (𝓞 E)) (z : B) (w : FillIndex186 N → 𝓞 E)

omit [NumberField E] in
theorem fillBij186 (hM : Function.Bijective M.mulVec)
    (hw : fillLinear186 R (fillPart186 U z) w = 1) :
    Function.Bijective (fillBig186 M R U z w).mulVec := by
  let L := fillMat186 R (fillPart186 U z) w
  have hl : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det,show L.det = 1 from hw]
    exact isUnit_one
  constructor
  · intro x y h
    obtain ⟨hx,hx'⟩ := (fillTest186 M R U z w x _).mp h
    obtain ⟨hy,hy'⟩ := (fillTest186 M R U z w y _).mp rfl
    have he := Matrix.mulVec_injective_of_isUnit hl (hx'.trans hy'.symm)
    have hxy : x ∘ Sum.inl = y ∘ Sum.inl :=
      hM.1 (funext (fun j => congrFun he (.inl j)))
    funext j
    cases j with
    | inl j => exact congrFun hxy j
    | inr j =>
      by_cases hj : j = z
      · subst j; exact congrFun he (.inr ())
      · exact (hx j hj).trans (hy j hj).symm
  · intro y
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hl (fillRhs186 U z y)
    obtain ⟨a,ha⟩ := hM.2 (v ∘ Sum.inl)
    let x : A ⊕ B → 𝓞 E := Sum.elim a (fun j => if j=z then v (.inr ()) else y (.inr j))
    refine ⟨x,(fillTest186 M R U z w x y).mpr ⟨?_,?_⟩⟩
    · intro j hj; simp [x,hj]
    · have he : fillPack186 M z x = v := by
        funext j
        cases j with
        | inl j => exact congrFun ha j
        | inr j => cases j; simp [fillPack186,x]
      rw [he]
      exact hv

omit [Fintype A] [Fintype B] in
theorem fillBigBound186 {Z : ℝ} (hZ : 2 ≤ Z) {k l : ℕ} (hl : (N:ℝ) ≤ Z^l)
    (hM : boundedEntries M Z) (hR : boundedEntries R Z) (hU : boundedEntries U Z)
    (hw : ∀ j σ, ‖fillEval186 σ (w j)‖ ≤ Z^k) :
    boundedEntries (fillBig186 M R U z w) (Z^(l+k+2)) := by
  have ho := one_le_two.trans hZ
  have hz := zero_le_one.trans ho
  have hk : Z^k ≤ Z^(l+k+2) := pow_le_pow_right₀ ho (by omega)
  have h1 : 1 ≤ Z^(l+k+2) := one_le_pow₀ ho
  have h2 : Z ≤ Z^(l+k+2) := le_self_pow₀ ho (by omega)
  have dotbd {d : ℕ} (hd : d ≤ k+1) (a b : Fin N → 𝓞 E) (σ : E →ₐ[ℚ] ℂ)
      (ha : ∀ i, ‖fillEval186 σ (a i)‖ ≤ Z^d) (hb : ∀ i, ‖fillEval186 σ (b i)‖ ≤ Z) :
      ‖fillEval186 σ (∑ i, a i * b i)‖ ≤ Z^(l+k+2) := by
    refine (fillNormDot186 a b σ ha hb).trans ?_
    refine (mul_le_mul_of_nonneg_right hl (mul_nonneg (pow_nonneg hz _) hz)).trans ?_
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ ho (by omega)
  intro i j σ
  change ‖fillEval186 σ (fillBig186 M R U z w i j)‖ ≤ _
  cases i with
  | inl i =>
    cases j with
    | inl a =>
      exact dotbd (d := 1) (by omega) (R (Fin.rev i)) (fun t => M t a) σ
        (fun t => by rw [pow_one]; exact hR _ t σ) (fun t => hM t a σ)
    | inr j => exact (hU (Fin.rev i) j σ).trans h2
  | inr i =>
    by_cases hi : i = z
    · subst i
      simp only [fillBig186,Matrix.of_apply,Sum.elim_inr,↓reduceIte]
      cases j with
      | inl a =>
        exact dotbd (d := k) (by omega) (w ∘ Sum.inl) (fun t => M t a) σ
          (fun t => hw _ σ) (fun t => hM t a σ)
      | inr j =>
        by_cases hj : j = z
        · subst j; simpa using (hw (.inr ()) σ).trans hk
        · simpa [hj] using (zero_le_one.trans h1)
    · simp only [fillBig186,Matrix.of_apply,Sum.elim_inr,hi,↓reduceIte]
      cases j with
      | inl j => simpa using (zero_le_one.trans h1)
      | inr j =>
        by_cases hj : j = i
        · subst j; simpa using h1
        · simpa [hj] using (zero_le_one.trans h1)

/-- The reverse-row completion over the ring of integers. Uniform in G,
all selected primes, the approximation matrix, and the padding entries.
No growth condition on Z other than Z ≥ 2 is needed. -/
theorem completeBasis186 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (X Y : Type) [Fintype X] [Fintype Y] :
    let m := Fintype.card (Letters X Y)
    ∃ k : ℕ, ∀ (Z : ℝ), 2 ≤ Z →
      ∀ G (M : Matrix (Fin m) (Letters X Y) (𝓞 K)),
      Function.Bijective M.mulVec → boundedEntries M Z →
      ∀ q : Fin m → ℕ, admissiblePrimes K G q →
      ∀ (R : Matrix (Fin m) (Fin m) (𝓞 K)) (U : Matrix (Fin m) (Extra X) (𝓞 K)),
      (∀ i j, i<j → R i j = 0) → (∀ i, R i i = (q i : 𝓞 K)) →
      boundedEntries R Z → boundedEntries U Z →
      (∀ j, ∀ v : PPlace K (q j), fullAt v.val
        (appendCols R (U.submatrix id (fun _ : Unit => (0 : Extra X))))) →
      ∃ T : Matrix (Fin m ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 K),
        Function.Bijective T.mulVec ∧ boundedEntries T (Z^k) ∧
        ∀ i, T (Sum.inl (Fin.rev i)) = appendCols (R*M) U i := by
  intro m
  obtain ⟨k,hk⟩ := fillReduce186 K m
  obtain ⟨l,hl⟩ := fillPower186 m
  refine ⟨l+k+2,fun Z hZ G M hm hM q hq R U ht hd hR hU hfull => ?_⟩
  let u := fillPart186 U 0
  have hu : boundedEntries u Z := fun i _ σ => hU i 0 σ
  have hp : ∀ j, (q j).Prime := fun j => (hq.2 j).1
  obtain ⟨w,hw,hb⟩ := hk Z hZ R u hR hu (fillRadius186 R q hp ht hd hR)
    (fillRaw186 R u q hp ht hd hfull)
  exact ⟨_,fillBij186 M R U 0 w hm hw,
    fillBigBound186 M R U 0 w hZ (hl Z hZ) hM hR hU hb,fillBigTop186 M R U 0 w⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fillBij186
#print axioms Erdos366.Skeleton.Neutral.fillBigBound186
#print axioms Erdos366.Skeleton.Neutral.completeBasis186
