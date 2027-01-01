import SK1492Column
import SK877End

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


open Finset WindowPrice
open scoped BigOperators
set_option maxHeartbeats 6300000
set_option maxRecDepth 32000
variable (p : Plan d G)

abbrev PastIndex1492 := Σ a : Fin p.A, Current d × Fin (batch G) × ↥(p.old a)

omit [IsGalois ℚ E] in
def pastWin1492 (a : Fin p.A) (c : Current d) (b : Fin (batch G))
    (z : L × Gal(E/ℚ) × Band) : Win E (Calibration.first d p).env :=
  let t := p.pkt a (onX d c)
  let f := RingOfIntegers.mapRingHom z.2.1.toRingHom
  (Win.marker (p.tag z.1) (fun r => f (t.leaf z.1 b r))
    (fun _ _ he => congrArg f (t.ht z.1 b he))).pull
      (f:=fun x : Assign d p (onX d) => x (a,c)) (fun _ _ _ h => h (a,c))

omit [IsGalois ℚ E] in
theorem pastArg1492 (a : Fin p.A) (c : Current d) (b : Fin (batch G))
    (z : L × Gal(E/ℚ) × Band) (x : Assign d p (onX d)) :
    arg1492 (pastWin1492 d p a c b z) x =
      z.2.1 ((p.pkt a (onX d c)).leaf z.1 b (x (a,c)) : E) ∧
    IsIntegral ℤ (arg1492 (pastWin1492 d p a c b z) x) := by
  have h : ((pastWin1492 d p a c b z).d : E) = 1 := rfl
  simp only [arg1492,h,div_one]
  exact ⟨rfl, RingOfIntegers.isIntegral_coe ((pastWin1492 d p a c b z).x x)⟩

omit [IsGalois ℚ E] in
theorem splitMarkers1492 :
    (Calibration.first d p).markers = currentOnly d p ((G:ℝ)^300) +
      ∑ j : PastIndex1492 d p, Test.win
        (pastWin1492 d p j.1 j.2.1 j.2.2.1 j.2.2.2.val)
        (expanded d j.2.2.2.val.1 j.2.2.2.val.2.2 1 one_pos G) ((G:ℝ)^300) := by
  change (∑ a, ∑ c : Current d, project d p (onX d) a c
      (windows d p a (onX d c) ((G:ℝ)^300) p.κ₀ p.pos (now d p (onX d c)) +
       windows d p a (onX d c) ((G:ℝ)^300) 1 one_pos (p.old a))) = _
  simp only [map_add, sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold currentOnly
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    have zero (c : Alphabet d) :
        windows d p a c ((G:ℝ)^300) p.κ₀ p.pos ∅ = 0 := by simp [windows]
    simp only [own,now,onX,Sum.elim_inl,Sum.elim_inr,zero]
    refine Eq.trans ?_ ((congrArg (· + 0) (add_zero _)).trans (add_zero _))
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact sum_eq_zero fun c _ => map_zero (project d p (onX d) a (.inl (.inr c)))
    · exact sum_eq_zero fun c _ => map_zero (project d p (onX d) a (.inr c))
  · simp only [PastIndex1492,Fintype.sum_sigma,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    simp only [windows,map_sum]
    rw [← Finset.sum_coe_sort (p.old a)]
    refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
    erw [project,Test.win,Test.pull_run,Cmd.pull]
    rfl

omit [IsGalois ℚ E] in
def pastPiece1492 (a : Fin p.A) (c : Current d) (b : Fin (batch G))
    (z : L × Gal(E/ℚ) × Band) :
    Past1492 E (Calibration.first d p).env where
  w := pastWin1492 d p a c b z
  B := expanded d z.1 z.2.2 1 one_pos G
  h := (G:ℝ)^300
  full := ⟨rfl,fun x => (pastArg1492 d p a c b z x).2⟩

omit [IsGalois ℚ E] in
theorem pastPrice1492 (a : Fin p.A) (c : Current d) (b : Fin (batch G))
    (z : L × Gal(E/ℚ) × Band) :
    (pastPiece1492 d p a c b z).fee p.κ₀ = oldCharge d p a c b z := by
  let J := expanded d z.1 z.2.2 1 one_pos G
  let w := pastWin1492 d p a c b z
  let f := fun x : Assign d p (onX d) =>
    z.2.1 ((p.pkt a (onX d c)).leaf z.1 b (x (a,c)) : E)
  let V := fun φ : E →+* ℂ =>
    Real.log (Real.sqrt (1 + 𝔼 x, ‖φ (f x)‖ ^ 2)) + modePsi (J.hi / J.lo)
  let C := p.κ₀ * (p.tag z.1).mass * (1/J.lo - 1/J.hi)
  change (∑ v : InfinitePlace E, (Place.inf v).weight *
    (p.κ₀ * ordinary1492 w J v.embedding)) = _
  rw [← places1471 (fun v : InfinitePlace E => p.κ₀ * ordinary1492 w J v.embedding)]
  have hw : w.cut.I = p.tag z.1 := rfl
  have ha (x) : arg1492 w x = f x := (pastArg1492 d p a c b z x).1
  trans C * 𝔼 φ, V φ
  · rw [Finset.mul_expect]
    refine expect_congr rfl fun φ _ => ?_
    have hh : (𝔼 i : (Calibration.first d p).Ω, ‖φ (f i)‖ ^ 2) =
        𝔼 i : Assign d p (onX d), ‖φ (f i)‖ ^ 2 := by
      refine expect_congr ?_ (fun _ _ => rfl)
      exact congrArg (@Finset.univ (Assign d p (onX d))) (Subsingleton.elim _ _)
    simp only [ordinary1492,hw,ha,norm875,C,V,mul_assoc,hh]
  · simp only [C,V,f,J,expect_eq_sum_div_card,card_univ,Embeddings.card,oldCharge]

omit [IsGalois ℚ E] in
theorem pastPacks1492 :
    ∃ (I : Type) (_ : Fintype I) (q : I → Past1492 E (Calibration.first d p).env),
      (Calibration.first d p).markers = currentOnly d p ((G:ℝ)^300) + (∑ i, (q i).test) ∧
      (∑ i, (q i).fee p.κ₀) = ∑ a, ∑ c, ∑ b, ∑ z ∈ p.old a, oldCharge d p a c b z := by
  refine ⟨PastIndex1492 d p, inferInstance, fun j =>
    pastPiece1492 d p j.1 j.2.1 j.2.2.1 j.2.2.2.val, splitMarkers1492 d p, ?_⟩
  simp only [PastIndex1492,Fintype.sum_sigma,Fintype.sum_prod_type,pastPrice1492]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  exact Finset.sum_coe_sort (p.old a) (oldCharge d p a c b)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.PastIndex1492
#print axioms Erdos366.Skeleton.Neutral.pastWin1492
#print axioms Erdos366.Skeleton.Neutral.pastArg1492
#print axioms Erdos366.Skeleton.Neutral.splitMarkers1492
#print axioms Erdos366.Skeleton.Neutral.pastPiece1492
#print axioms Erdos366.Skeleton.Neutral.pastPrice1492
#print axioms Erdos366.Skeleton.Neutral.pastPacks1492
