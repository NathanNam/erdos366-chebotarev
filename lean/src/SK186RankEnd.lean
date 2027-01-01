import SK186RankTri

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

open Finset Module
open scoped Pointwise

/-- Places of all the indicated characteristics. -/
def sites186 (K : Type) [Field K] [NumberField K] (q : Fin N → ℕ) :
    Finset (FinPlace K) :=
  univ.biUnion (fun i => (FinPlace.finite_resPrime K (q i)).toFinset)

theorem siteMem186 (q : Fin N → ℕ) (v : FinPlace E) :
    v ∈ sites186 E q ↔ ∃ i, v.resPrime.val = q i := by
  simp [sites186]

theorem siteCount186 {G : ℕ} (q : Fin N → ℕ) (hq : admissiblePrimes E G q) :
    (sites186 E q).card ≤ N * finrank ℤ (𝓞 E) := by
  have hcount (j : Fin N) :
      (FinPlace.finite_resPrime E (q j)).toFinset.card = finrank ℤ (𝓞 E) := by
    let s := (FinPlace.finite_resPrime E (q j)).toFinset
    have he : fibre s (q j) = s := by ext w; simp [fibre,s]
    have hall : AboveAll s (q j) := by intro w hw; simpa [s] using hw
    have hC := split_count s _ (hq.2 j).1 hall (hq.2 j).2.1
    rw [Fintype.card_coe,he] at hC
    exact hC
  unfold sites186
  apply card_biUnion_le.trans
  simp [hcount]

theorem siteLarge186 {L G : ℕ} (hG : L < G)
    (q : Fin N → ℕ) (hq : admissiblePrimes E G q) :
    ∀ v ∈ sites186 E q, L < v.resPrime.val := by
  intro v hv
  obtain ⟨j,hj⟩ := (siteMem186 q v).mp hv
  rw [hj]
  have h₁ : (1 : ℝ) ≤ G := by exact_mod_cast (show 1 ≤ G by omega)
  have h₂ : (G:ℝ) ≤ (G:ℝ)^3 := le_self_pow₀ h₁ (by decide)
  have h₃ : (G:ℝ) ≤ Real.exp ((G:ℝ)^3) := by
    linarith [Real.add_one_le_exp ((G:ℝ)^3)]
  exact hG.trans_le (by exact_mod_cast h₃.trans (hq.2 j).2.2.1)

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The initial column fills the possible single deficit for R. Keep it
when passing to the tail, so card X further bounded columns suffice. -/
theorem make186 (s : Finset (FinPlace E)) (L : ℕ)
    (hs : s.card ≤ L) (hp : ∀ v ∈ s, L < v.resPrime.val)
    (M : Matrix (Fin N) (Letters X Y) (𝓞 E)) (hm : Function.Surjective M.mulVec)
    (R : Matrix (Fin N) (Fin N) (𝓞 E))
    (hr : ∀ v ∈ s, N ≤ finrank (rf186 v) (colSpace186 v R) + 1) :
    ∃ U : Matrix (Fin N) (Extra X) (𝓞 E),
      boundedEntries U (((L*L : ℕ) : ℝ) + 1) ∧
      ∀ v ∈ s,
        fullAt v (appendCols (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))) U) ∧
        fullAt v (appendCols R (U.submatrix id (fun _ : Unit => (0 : Extra X)))) := by
  obtain ⟨x,hx,hout⟩ := avoid186 (fun v => colSpace186 v R) s L hs hp
  have htop (v) (hv : v ∈ s) :
      colSpace186 v R ⊔ (rf186 v) ∙ grid186 v x = ⊤ :=
    filled186 _ (advance186 _ _ 0 (hr v hv) (hout v hv))
  let D := R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))
  let W (v : FinPlace E) := colSpace186 v D ⊔ (rf186 v) ∙ grid186 v x
  obtain ⟨y,hy,hfill⟩ := fill186 s L W hs hp (Fintype.card X)
    (fun v hv => tailRank186 v R M hm x (htop v hv))
  let z : Extra X → Fin N → ℕ := Fin.cons x y
  let U : Matrix (Fin N) (Extra X) (𝓞 E) := Matrix.of fun i j => (z j i : 𝓞 E)
  have h0 (i : Fin N) : U i 0 = (x i : 𝓞 E) := by simp [U,z]
  have hS (j : Fin (Fintype.card X)) (i : Fin N) : U i j.succ = (y j i : 𝓞 E) := by
    simp [U,z]
  have hz (j : Extra X) (i : Fin N) : z j i ≤ s.card*L := by
    cases j using Fin.cases with
    | zero => simpa [z] using hx i
    | succ j => simpa [z] using hy j i
  refine ⟨U,?_,fun v hv => ⟨?_,?_⟩⟩
  · intro i j σ
    have hle : (z j i : ℝ) ≤ ((L*L : ℕ) : ℝ) := by
      exact_mod_cast (hz j i).trans (Nat.mul_le_mul_right _ hs)
    simpa [U] using hle.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  · apply fullOfSpan186
    refine hfill v hv _ (sup_le (containsLeft186 v D U) ?_)
      (fun j => containsRight186 v D U j.succ (y j) (hS j))
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (containsRight186 v D U 0 x h0))
  · apply fullOfSpan186
    apply eq_top_iff.mpr
    rw [← htop v hv]
    let U₀ := U.submatrix id (fun _ : Unit => (0 : Extra X))
    exact sup_le (containsLeft186 v R U₀) (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (containsRight186 v R U₀ () x h0)))

/-- The two simultaneous residue-rank conclusions and the uniform
embedding bound from the reverse-row certificate. -/
theorem ranks186 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (X Y : Type) [Fintype X] [Fintype Y] :
    let m := Fintype.card (Letters X Y)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (M : Matrix (Fin m) (Letters X Y) (𝓞 K)), Function.Bijective M.mulVec →
      ∀ q : Fin m → ℕ, admissiblePrimes K G q →
      ∀ R : Matrix (Fin m) (Fin m) (𝓞 K), (∀ i j, i < j → R i j = 0) →
        (∀ i, R i i = (q i : 𝓞 K)) →
      ∃ U : Matrix (Fin m) (Extra X) (𝓞 K), boundedEntries U C ∧
        ∀ j, ∀ v : PPlace K (q j),
          fullAt v.val (appendCols (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))) U) ∧
          fullAt v.val (appendCols R (U.submatrix id (fun _ : Unit => (0 : Extra X)))) := by
  intro m
  let L := m * finrank ℤ (𝓞 K)
  refine ⟨((L*L : ℕ) : ℝ) + 1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop L] with G hG
  intro M hm q hq R ht hd
  have hr (v) (hv : v ∈ sites186 K q) :
      m ≤ finrank (rf186 v) (colSpace186 v R) + 1 := by
    obtain ⟨i,hi⟩ := (siteMem186 q v).mp hv
    exact atSite186 v R q hq.1 (fun i => (hq.2 i).1) i hi ht hd
  obtain ⟨U,hu,hf⟩ := make186 (sites186 K q) L (siteCount186 q hq)
    (siteLarge186 hG q hq) M hm.2 R hr
  exact ⟨U,hu,fun j v => hf v.val ((siteMem186 q v.val).mpr ⟨j,v.property⟩)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sites186
#print axioms Erdos366.Skeleton.Neutral.siteMem186
#print axioms Erdos366.Skeleton.Neutral.siteCount186
#print axioms Erdos366.Skeleton.Neutral.siteLarge186
#print axioms Erdos366.Skeleton.Neutral.make186
#print axioms Erdos366.Skeleton.Neutral.ranks186
