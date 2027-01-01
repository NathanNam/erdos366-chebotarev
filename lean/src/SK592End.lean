import SK286End
import SK457End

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
variable (p : Plan d G) (l : L)
    (s : Gal(E/ℚ) → Prop) (β : Fin 2 → Band)


abbrev blocks592 := Fin p.A × ↥d.positiveMass × Fin (batch G)

omit [IsGalois ℚ E] [Fintype L] in
def label592 (g : Gal(E/ℚ)) : L × Gal(E/ℚ) × Band :=
  (l,g,β (if s g then 0 else 1))

omit [IsGalois ℚ E] in
def sample592 (j : blocks592 d p) (x : Assign d p (onX d)) : E :=
  sample244 d p j.1 j.2.1 l j.2.2 (x (j.1,.inl (.inl j.2.1)))

omit [IsGalois ℚ E] in
def marker592 (g : Gal(E/ℚ)) (a : Fin p.A) (i : ↥d.positiveMass)
    (b : Fin (batch G)) : Win E (p.pkt a (.inl (.inl i))).env :=
  let t := p.pkt a (.inl (.inl i))
  let f := RingOfIntegers.mapRingHom g.toRingHom
  Win.marker (p.tag l) (fun r => f (t.leaf l b r))
    (fun _ _ he => congrArg f (t.ht l b he))

omit [IsGalois ℚ E] in
def win592 (z : Gal(E/ℚ) × blocks592 d p) : Win E (Calibration.first d p).env :=
  (marker592 d p l z.1 z.2.1 z.2.2.1 z.2.2.2).pull
    (f:=fun x : Assign d p (onX d) => x (z.2.1,.inl (.inl z.2.2.1)))
    (fun _ _ _ h => h (z.2.1,.inl (.inl z.2.2.1)))

omit [IsGalois ℚ E] in
theorem read592 (g : Gal(E/ℚ)) (j : blocks592 d p) (x : Assign d p (onX d)) :
    ((win592 d p l (g,j)).x x : E) = g (sample592 d p l j x) := rfl

omit [IsGalois ℚ E] in
theorem row592 (a : Fin p.A) (i : ↥d.positiveMass) (T : ℝ) (B : Fin 2 → Band)
    (hu : p.current i = univ.image (label592 l s β))
    (he : ∀ u, expanded d l (β u) p.κ₀ p.pos G = B u) :
    own d p a i T = ∑ g : Gal(E/ℚ), ∑ b : Fin (batch G),
      Test.win (win592 d p l (g,a,i,b)) (B (if s g then 0 else 1)) T := by
  have hi : Function.Injective (label592 l s β) := fun _ _ e =>
    congrArg (fun z : L × Gal(E/ℚ) × Band => z.2.1) e
  simp only [own,windows,hu,Finset.sum_image hi.injOn,map_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
  rw [← he]
  erw [project,Test.win,Test.pull_run,Cmd.pull]
  rfl

omit [IsGalois ℚ E] in
theorem plain592 (ho : ∀ a, p.old a = ∅) :
    (Calibration.first d p).markers = currentOnly d p ((G:ℝ)^300) := by
  change (∑ a, ∑ c : Padded d ⊕ Coord n S, project d p (onX d) a c
      (windows d p a (onX d c) ((G:ℝ)^300) p.κ₀ p.pos (now d p (onX d c)) +
       windows d p a (onX d c) ((G:ℝ)^300) 1 one_pos (p.old a))) =
      ∑ a, ∑ i, own d p a i ((G:ℝ)^300)
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have zero (c : Alphabet d) (v : ℝ) (hv : 0 < v) :
      windows d p a c ((G:ℝ)^300) v hv ∅ = 0 := by simp [windows]
  simp only [ho,zero,own,now,onX,Sum.elim_inl,Sum.elim_inr]
  have keep (c : Padded d ⊕ Coord n S) (U : Test E (p.pkt a (onX d c)).env) :
      project d p (onX d) a c (U + 0) = project d p (onX d) a c U :=
    congrArg (project d p (onX d) a c) (add_zero U)
  have away (c : Padded d ⊕ Coord n S) :
      project d p (onX d) a c (0 + 0) = 0 :=
    (keep c 0).trans (map_zero _)
  refine Eq.trans ?_ ((congrArg (· + 0) (add_zero _)).trans (add_zero _))
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      exact keep (.inl (.inl i)) _
    · exact Finset.sum_eq_zero fun c _ => away (.inl (.inr c))
  · exact Finset.sum_eq_zero fun c _ => away (.inr c)

omit [IsGalois ℚ E] in
theorem markers592 (r : ↥d.positiveMass → L) (F : ↥d.positiveMass → Fin 2 → Band)
    (B : Fin 2 → Band)
    (hu : ∀ i, p.current i = univ.image (label592 (r i) s (F i)))
    (he : ∀ i u, expanded d (r i) (F i u) p.κ₀ p.pos G = B u)
    (ho : ∀ a, p.old a = ∅) :
    (Calibration.first d p).markers = ∑ z : Gal(E/ℚ) × blocks592 d p,
      Test.win (win592 d p (r z.2.2.1) z) (B (if s z.1 then 0 else 1)) ((G:ℝ)^300) := by
  rw [plain592 d p ho]
  unfold currentOnly
  simp only [blocks592,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => row592 d p (r i) s (F i) a i _ B (hu i) (he i)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blocks592
#print axioms Erdos366.Skeleton.Neutral.label592
#print axioms Erdos366.Skeleton.Neutral.sample592
#print axioms Erdos366.Skeleton.Neutral.marker592
#print axioms Erdos366.Skeleton.Neutral.win592
#print axioms Erdos366.Skeleton.Neutral.read592
#print axioms Erdos366.Skeleton.Neutral.row592
#print axioms Erdos366.Skeleton.Neutral.plain592
#print axioms Erdos366.Skeleton.Neutral.markers592
