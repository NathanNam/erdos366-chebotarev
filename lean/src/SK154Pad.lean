import SK154Order

/-! Integral stages before choosing a finite set of places. A separate
choice of support replaces the empty set. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)
variable [IsGalois ℚ E] (W : Family E) (Y : System E (Module.finrank ℚ E) n) (g : Erdos366.DMap.Padding d)

def stageRows : Matrix (Padded d) (Coord n S) (𝓞 E) :=
  Matrix.of fun i j => match i with
    | .inl a => ⟨g.scale a.val * d.rows.packetRows a.val j, g.integral a.val a.property j⟩
    | .inr (.inl k) => ⟨g.aux k j, g.integralAux k j⟩
    | .inr (.inr k) => if k = j then 1 else 0

def makeStage : Stage d where
  family := W
  Y := Y
  a i := g.scale i.val
  rows := stageRows d g
  xOrd := stageXOrder d
  yOrd := stageYOrder d
  readAt := (stageOrdinal d).symm
  pr := ∅

theorem makeStage_active (i : ↥d.positiveMass) (j : Coord n S) :
    ((makeStage d W Y g).rows (.inl i) j : E) =
      g.scale i.val * d.rows.packetRows i.val j := rfl

theorem makeStage_aux (i j : Coord n S) :
    ((makeStage d W Y g).rows (.inr (.inl i)) j : E) = g.aux i j := rfl

theorem makeStage_id (i j : Coord n S) :
    ((makeStage d W Y g).rows (.inr (.inr i)) j : E) =
      if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [makeStage,stageRows,h]

omit [IsGalois ℚ E] in
theorem stageRows_span :
    Submodule.span E (Set.range (fun i : Padded d => fun j : Coord n S =>
      (stageRows d g i j : E))) = ⊤ := by
  apply top_unique
  intro v _
  have e : v = ∑ i : Coord n S, v i •
      (fun j : Coord n S => (stageRows d g (.inr (.inr i)) j : E)) := by
    funext j
    simp [Finset.sum_apply,stageRows,apply_ite]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨.inr (.inr i),rfl⟩

omit [IsGalois ℚ E] in
theorem stageRows_independent (σ : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u) :
    LinearIndependent E (fun i : {i : ↥d.positiveMass // 0 < counts d.marked i.val σ u} =>
      fun j : Coord n S => (stageRows d g (.inl i.val) j : E)) := by
  let f : {i : ↥d.positiveMass // 0 < counts d.marked i.val σ u} →
      {j : P // 1 ≤ counts d.marked j σ u} := fun i => ⟨i.val.val,i.property⟩
  have hi : Function.Injective f := by
    intro i j h
    have he : (f i).val = (f j).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hl := (d.rows.basis σ u hu 1 one_pos).independent.comp f hi
  exact hl.units_smul (fun i => Units.mk0 (g.scale i.val.val) (g.nz i.val.val i.val.property))

theorem makeStage_pad : padded d (makeStage d W Y g) := by
  refine ⟨fun i => ⟨g.nz i.val i.property, makeStage_active d W Y g i⟩,
    fun _ _ => rfl, stageRows_span d g, ?_⟩
  intro σ m u hu
  have hp : 0 < d.mesh.z m.val :=
    d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn
      (Nat.zero_le d.mesh.N) m.isLt.le (Nat.zero_le _))
  exact stageRows_independent d g σ u (hp.trans hu.1)

theorem makeStage_order : ordered d (makeStage d W Y g) := by
  have h := (rankEnumeration (stageRank d)).choose_spec
  exact ⟨fun i j hij => h i j (stageRank_prior d i j hij),
    fun i j hij => h _ _ (stageRank_rev d i j hij),stageOrdinal_read d⟩

end
end Erdos366.Skeleton.Neutral
