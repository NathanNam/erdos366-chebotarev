import FlagEnd

/-! Exact volume at a positive cut outside the class being exchanged.
The input level bases are arbitrary. We take packet rows in the output
coordinates of the source maps, and construct a RowBasis of determinant
one whose new rows are the pure basis rows of the two target levels.
For an increase we enumerate the W rows first. -/
namespace Global366.SlotEnergy.Component.Away
open Submodule Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {K V W I J : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I] [Fintype J]

def pureRows (a : I → V) (b : J → W) : I ⊕ J → V × W :=
  Sum.elim (fun i => (a i,0)) (fun j => (0,b j))

def shearRows (a : I → V) (b : J → W) (F : V →ₗ[K] W) : I ⊕ J → V × W :=
  Sum.elim (fun i => (a i,F (a i))) (fun j => (0,b j))

variable {a : I → V} {b : J → W}

theorem shear_independent (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (F : V →ₗ[K] W) : LinearIndependent K (shearRows a b F) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f he
  rw [Fintype.sum_sum_type] at he
  have e1 : ∑ i, f (.inl i) • a i = 0 := by
    simpa [shearRows, Prod.fst_sum] using congrArg Prod.fst he
  have h1 : ∀ i, f (.inl i) = 0 :=
    Fintype.linearIndependent_iff.mp ha (fun i => f (.inl i)) e1
  have e2 : ∑ j, f (.inr j) • b j = 0 := by
    simpa [shearRows,Prod.snd_sum,h1] using congrArg Prod.snd he
  have h2 : ∀ j, f (.inr j) = 0 :=
    Fintype.linearIndependent_iff.mp hb (fun j => f (.inr j)) e2
  rintro (i|j)
  · exact h1 i
  · exact h2 j

theorem pure_independent (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    LinearIndependent K (pureRows a b) := by
  simpa [shearRows,pureRows] using shear_independent ha hb (0 : V →ₗ[K] W)

theorem direct_basis [dI : DecidableEq I] {a t : I → V}
    (ha : LinearIndependent K a) (M : Matrix I I K) (hd : M.det = 1)
    (hc : ∀ j, t j = ∑ i, M j i • a i) :
    ∃ D : RowBasis K a t, D.determinant = 1 ∧ D.change = M := by
  have he : @Matrix.det I (fun i j => Classical.propDecidable (i = j)) _ K _ M = 1 := by
    rw [Subsingleton.elim (show DecidableEq I from fun i j => Classical.propDecidable (i = j)) dI]
    exact hd
  exact ⟨⟨Equiv.refl _,M,ha,hc,fun hz => one_ne_zero (he.symm.trans hz)⟩,he,rfl⟩

theorem shear_explicit (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (F : V →ₗ[K] W) (h : ∀ i, F (a i) ∈ span K (Set.range b)) :
    ∃ (C : Matrix I J K) (D : RowBasis K (shearRows a b F) (pureRows a b)),
      D.determinant = 1 ∧ D.change = Matrix.fromBlocks 1 C 0 1 := by
  have hc (i : I) : ∃ c : J → K, ∑ j, c j • b j = -F (a i) :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (neg_mem (h i))
  choose c he using hc
  let C : Matrix (I ⊕ J) (I ⊕ J) K := Matrix.fromBlocks 1 (Matrix.of c) 0 1
  have hd : (C.submatrix id (Equiv.refl _)).det = 1 := by
    change C.det = 1
    unfold C
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul]
  have hc' (l : I ⊕ J) : pureRows a b l = ∑ z, C l z • shearRows a b F z := by
    rw [Fintype.sum_sum_type]
    cases l with
    | inl i =>
      apply Prod.ext <;>
        simp [C,pureRows,shearRows,Matrix.one_apply,ite_smul,Prod.fst_sum,Prod.snd_sum,he]
    | inr j =>
      simp [C,pureRows,shearRows,Matrix.one_apply,ite_smul]
  exact ⟨Matrix.of c,direct_basis (shear_independent ha hb F) C hd hc'⟩

theorem shear_volume (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (F : V →ₗ[K] W) (h : ∀ i, F (a i) ∈ span K (Set.range b)) :
    ∃ D : RowBasis K (shearRows a b F) (pureRows a b), D.determinant = 1 := by
  obtain ⟨_,D,hd,_⟩ := shear_explicit ha hb F h
  exact ⟨D,hd⟩

theorem shear_change (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (F : V →ₗ[K] W) (h : ∀ i, F (a i) ∈ span K (Set.range b))
    (D : RowBasis K (shearRows a b F) (pureRows a b)) :
    ∃ C : Matrix I J K, D.change = Matrix.fromBlocks 1 C 0 1 := by
  obtain ⟨C,E,_,he⟩ := shear_explicit ha hb F h
  exact ⟨C,(D.change_unique E).trans he⟩

def raiseMap (ι : W →ₗ[K] V) (x : V × W) : W × V :=
  (x.2, x.1 + ι x.2)

def lowerMap (π : V →ₗ[K] W) (x : V × W) : V × W :=
  (x.1,x.2 - π x.1)

theorem increase_volume (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (ι : W →ₗ[K] V) (h : span K (Set.range b) = ⊥ ∨ span K (Set.range a) = ⊤) :
    ∃ D : RowBasis K (raiseMap ι ∘ pureRows a b ∘ (Equiv.sumComm J I)) (pureRows b a),
      D.determinant = 1 := by
  have hm : raiseMap ι ∘ pureRows a b ∘ (Equiv.sumComm J I) = shearRows b a ι := by
    funext z
    cases z <;> simp [pureRows,raiseMap,shearRows]
  rw [hm]
  apply shear_volume hb ha
  intro j
  have hj : b j ∈ span K (Set.range b) := subset_span ⟨j,rfl⟩
  have hlevel := (increase_away _ _ ι h).1 (b j)
  exact neg_mem_iff.mp ((hlevel.mpr hj).1)

theorem decrease_volume (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (π : V →ₗ[K] W) (h : span K (Set.range a) = ⊥ ∨ span K (Set.range b) = ⊤) :
    ∃ D : RowBasis K (lowerMap π ∘ pureRows a b) (pureRows a b), D.determinant = 1 := by
  have hm : lowerMap π ∘ pureRows a b = shearRows a b (-π) := by
    funext z
    cases z <;> simp [pureRows,lowerMap,shearRows]
  rw [hm]
  apply shear_volume ha hb
  intro i
  have hi : a i ∈ span K (Set.range a) := subset_span ⟨i,rfl⟩
  exact neg_mem (((decrease_away _ _ π h).1 (a i)).mpr hi).2


/-- The input can be listed in its original block order. The recorded
column identification then accounts for the permutation. -/
theorem reindex_input {U : Type} [Fintype U] (old : I → V) (new : J → V)
    (e : U ≃ I) (h : ∃ D : RowBasis K (old ∘ e) new, D.determinant = 1) :
    ∃ D : RowBasis K old new, D.determinant = 1 := by
  obtain ⟨D,hd⟩ := h
  have hi : LinearIndependent K old := by
    have hx := D.independent.comp e.symm e.symm.injective
    rw [show (old ∘ e) ∘ e.symm = old by funext j; simp] at hx
    exact hx
  let C := D.change.submatrix id e.symm
  have hc (j : J) : new j = ∑ i, C j i • old i := by
    rw [D.coordinates j,← Equiv.sum_comp e (fun i => C j i • old i)]
    simp [C,Function.comp_def]
  have hD : (C.submatrix id (D.reindex.trans e)).det = 1 := by
    rw [show C.submatrix id (D.reindex.trans e) = D.change.submatrix id D.reindex by
      ext i j; simp [C]]
    exact hd
  exact ⟨⟨D.reindex.trans e,C,hi,hc,by rw [hD]; exact one_ne_zero⟩,hD⟩

theorem increase_original (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (ι : W →ₗ[K] V) (h : span K (Set.range b) = ⊥ ∨ span K (Set.range a) = ⊤) :
    ∃ D : RowBasis K (raiseMap ι ∘ pureRows a b) (pureRows b a), D.determinant = 1 :=
  reindex_input _ _ (Equiv.sumComm J I) (increase_volume ha hb ι h)

/-- Summing copies is an exact identity on the active coordinates of
the unique possible active copy. Residual rows can be present. -/
theorem join_volume {C : Type} [Fintype C] {i : C} {A : C → Submodule K V}
    (h : ∀ j, j ≠ i → A j = ⊥) (v : I → C → V)
    (hv : ∀ l, v l ∈ Submodule.pi Set.univ A)
    (ha : LinearIndependent K (fun l => v l i)) (hb : LinearIndependent K b) :
    ∃ D : RowBasis K ((joinLevel K C V W) ∘ pureRows v b)
      (pureRows (fun l => v l i) b), D.determinant = 1 := by
  have he : (joinLevel K C V W) ∘ pureRows v b = pureRows (fun l => v l i) b := by
    funext j
    cases j with
    | inl l => exact Prod.ext (sum_selected h (hv l)) rfl
    | inr j => simp [pureRows,joinLevel]
  rw [he]
  have hi := pure_independent ha hb
  have hh (j : I ⊕ J) : pureRows (fun l => v l i) b j =
      ∑ u, (1 : Matrix (I ⊕ J) (I ⊕ J) K) j u • pureRows (fun l => v l i) b u := by
    simp [Matrix.one_apply,ite_smul]
  obtain ⟨D,hd,_⟩ := direct_basis hi 1 Matrix.det_one hh
  exact ⟨D,hd⟩

theorem zero_charge [NumberField K] {old : I → V} {new : J → V}
    (h : ∃ D : RowBasis K old new, D.determinant = 1) (E : RowBasis K old new) :
    RowSystem.avgLog E.determinant = 0 := by
  obtain ⟨D,hd⟩ := h
  have hlog (τ : K →ₐ[ℚ] ℂ) : Real.log ‖τ E.determinant‖ = 0 := by
    rw [E.determinant_norm D τ rfl rfl,hd,map_one,norm_one,Real.log_one]
  simp [RowSystem.avgLog,hlog]

end
end Global366.SlotEnergy.Component.Away

#print axioms Global366.SlotEnergy.Component.Away.shear_explicit
#print axioms Global366.SlotEnergy.Component.Away.shear_change
#print axioms Global366.SlotEnergy.Component.Away.shear_volume
#print axioms Global366.SlotEnergy.Component.Away.increase_volume
#print axioms Global366.SlotEnergy.Component.Away.decrease_volume

#print axioms Global366.SlotEnergy.Component.Away.increase_original
#print axioms Global366.SlotEnergy.Component.Away.join_volume
#print axioms Global366.SlotEnergy.Component.Away.zero_charge
