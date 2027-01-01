import SK1187Oriented
import SK1187Places
import SK1079End
import SK1171End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Matrix Finset Real Erdos366.Chain Erdos366.Noise Erdos366.Head WindowPrice
open scoped BigOperators
attribute [local instance] Test1162.fx Test1162.nx
set_option maxHeartbeats 10000000
set_option maxRecDepth 98000
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {t : ℕ}
    {T : Fin t → Test1162 K} {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 T φ)
local notation "D₀" => fun a => Fin (Cascade1162.m (Partition1162.c Q a))
local notation "N₀" => fun a => Cascade1162.n (Partition1162.c Q a)
local notation "G₀" => fun a => Edge1074 ((D₀) a) ((N₀) a)

def input1187 (τ : K →+* ℂ) (a : Fin Q.k) (s : ∀ u, (T u).X) :=
  samples1186 (Q.c a) τ s

def combined1187 (C₀ : ℝ) (τ : K →+* ℂ) (a : Fin Q.k) (W : Plan692 ((G₀) a) ((D₀) a) ((N₀) a)) :=
  let p := masses1186 (Q.c a)
  half1140 (N:=N₀) (I:=G₀) (D:=D₀) a W (input1187 Q τ a) -
    (∑ i, ∑ j : Fin (W.bs.length+1), p j.val i * track691 W.bs W.e W.ρ i j) +
      ∑ i, p 0 i * (C₀ + (log (p 0 i) - eulerMascheroniConstant)/2)

theorem programs1187 (h : ∀ v, InfinitePlace.mk (φ v) = v) (C₀ C ε : ℝ)
    (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ (W : (K →+* ℂ) → ∀ a : Fin Q.k, Plan692 ((G₀) a) ((D₀) a) ((N₀) a))
      (R : ∀ τ a, Run692 K (W τ a) τ)
      (Z : (K →+* ℂ) → ∀ a : Fin Q.k, Matrix ((D₀) a) ((D₀) a) (MvPolynomial ((G₀) a) K)),
      (∀ τ a, (W τ a).l = freq1186 (Q.c a) 0) ∧
      (∀ τ a (j : Fin (W τ a).bs.length),
        ((W τ a).bs.get j).l = freq1186 (Q.c a) (j.val+1)) ∧
      (∀ᶠ M : ℝ in atTop, ∀ τ a,
        fit1068 (W τ a) τ (fun _ => C₀) (C+1) ε M (R τ a) (Z τ a)) ∧
      (∀ τ a, combined1187 Q C₀ τ a (W τ a) =
        nodeTotal1162 T (Q.c a) (InfinitePlace.mk τ) (φ (InfinitePlace.mk τ))) ∧
      ∀ {F : Type} [Field F] [NumberField F] (ι : K →+* F),
        (∑ w : InfinitePlace F, (Place.inf w).weight *
          ∑ a, combined1187 Q C₀ (w.embedding.comp ι) a (W (w.embedding.comp ι) a)) =
        ∑ v : InfinitePlace K, (Place.inf v).weight *
          ∑ a, nodeTotal1162 T (Q.c a) v (φ v) := by
  choose W _hp hl ho hr hn using fun τ a => oriented1187 (Q.c a) h τ C₀
  obtain ⟨R,Z,hfit⟩ := programs1079 W (fun τ => τ)
    (fun τ => IsTotallyComplex.complexEmbedding_not_isReal τ)
    (fun _ _ => C₀) hr (C+1) ε (by positivity) he
  have heq (τ : K →+* ℂ) (a) : combined1187 Q C₀ τ a (W τ a) =
      nodeTotal1162 T (Q.c a) (InfinitePlace.mk τ) (φ (InfinitePlace.mk τ)) := hn τ a
  refine ⟨W,R,Z,hl,ho,hfit,heq,?_⟩
  intro F iF nF ι
  simp only [heq]
  exact descend1187 ι (fun v => ∑ a, nodeTotal1162 T (Q.c a) v (φ v))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.input1187
#print axioms Erdos366.Skeleton.Neutral.combined1187
#print axioms Erdos366.Skeleton.Neutral.programs1187
