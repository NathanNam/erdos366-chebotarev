import SK146End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)
variable {X B C D : Type} [Finite X] [Nonempty X] {A : Env X}
  [Fintype B] [Fintype C] [Fintype D]
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {W : World Z.series} {u : W.Val (fun _ => X)}

theorem seesGrid (f : B → C → D → WindowPrice.Test E A) :
    W.Sees ((∑ i, ∑ z, ∑ j, f i z j).read Z) u ↔
    W.Assigns (fun _ => A) u ∧ ∀ i z j, W.Sees ((f i z j).read Z) u := by
  simp only [WindowPrice.Test.read_sum, World.sees_finset_sup, Finset.mem_univ, forall_const]
  exact ⟨fun h => ⟨h.1,fun i z => ((h.2 i).2 z).2⟩,
    fun h => ⟨h.1,fun i => ⟨h.1,fun z => ⟨h.1,h.2 i z⟩⟩⟩⟩

theorem seesCell (f : WindowPrice.Tap E A) (h : ℝ) :
    W.Sees ((WindowPrice.Test.tap f h).read Z) u ↔
      W.Assigns (fun _ => A) u ∧
      W.HasTapMod f.cut h f.m (fun i w => f.x (u i w)) := by
  rw [WindowPrice.Test.read_tap]
  exact World.sees_tapMod f.typed

variable (R : Readings E C G)
  {x₀ : W.Val (fun _ => R.Ω)} (M : Matrix D C (𝓞 E)) (h : D → ℝ)

theorem seesExtension :
    W.Sees ((extension R M h).read Z) x₀ ↔
      W.Assigns (fun _ => R.env) x₀ ∧
      ∀ i z j, W.HasTapMod (.full R.out) (R.floor i + h j) 0
        (fun q w => signal R i z (M j) (x₀ q w)) := by
  unfold extension
  rw [seesGrid]
  constructor
  · exact fun hs => ⟨hs.1,fun i z j => ((seesCell Z _ _).mp (hs.2 i z j)).2⟩
  · exact fun hs => ⟨hs.1,fun i z j => (seesCell Z _ _).mpr ⟨hs.1,hs.2 i z j⟩⟩

end
end Erdos366.Skeleton.Neutral
