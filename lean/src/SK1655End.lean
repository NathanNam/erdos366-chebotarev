import SK1583End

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Global366.GainLink.Packet
open WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped BigOperators NumberField
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 2600000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable {I : Type} [Fintype I] {v : FinPlace E} {κ : ℝ}
theorem prior1655 (Z : ScaledModel v κ) (p : Plan d G) (i : I → Alphabet d) :
    (restrictTo d p i).background.read Z =
      (∑ x : Fin p.A × I,
        project d p i x.1 x.2 (p.pkt x.1 (i x.2)).taps).read Z := by
  have zero (a : Fin p.A) (c : Alphabet d) :
      (tapped d p a c).read Z = (p.pkt a c).taps.read Z := by
    simp only [tapped, Test.read_add, Test.read_sum, Test.read_tap,
      Tap.read_zero, Finset.sup_bot, sup_bot_eq]
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ c, project d p i a c (tapped d p a (i c))).read Z = _
  simp only [Test.read_sum]
  refine Finset.sup_congr rfl fun a _ => Finset.sup_congr rfl fun c _ => ?_
  unfold project
  erw [Test.read_pull,Test.read_pull,zero]

theorem generic1655 (Z : ScaledModel v κ) (p : Plan d G) (i : I → Alphabet d)
    (b : ∀ x : Fin p.A × I, Family (p.pkt x.1 (i x.2)).Ω) (e : ℝ)
    (he : ∀ x, extends1503 (p.pkt x.1 (i x.2)).taps (b x) e)
    (P : (Fin p.A × I) → Read Z.series (fun _ => (restrictTo d p i).env))
    (hp : ∀ x, (P x).Realizes (fun k =>
      (b x (Z.series.lab k)).comap (fun u : (restrictTo d p i).Ω => u x))) :
    ∃ c z : Family (restrictTo d p i).Ω,
      (Finset.univ.sup P).Realizes (fun k => z (Z.series.lab k)) ∧
      ((restrictTo d p i).background.read Z).Realizes (fun k => c (Z.series.lab k)) ∧
      Covers Z (restrictTo d p i).env c z (∑ _ : Fin p.A × I, e) := by
  let Q : Fin p.A × I → Family (restrictTo d p i).Ω :=
    fun x m => (b x m).comap (fun y : (restrictTo d p i).Ω => y x)
  obtain ⟨c,u,h⟩ := sumReal1503 (X:=fun x : Fin p.A × I => (p.pkt x.1 (i x.2)).Ω)
    (fun x => (p.pkt x.1 (i x.2)).env) (fun x => (p.pkt x.1 (i x.2)).taps) b (fun _ => e)
    (fun x y => y x) (B:=(restrictTo d p i).env) (fun a _ _ _ h₀ => h₀ a) he Finset.univ Z
  refine ⟨c,fun m => ∑ x, Q x m,?_,?_,h⟩
  · exact families1583 Z (A:=(restrictTo d p i).env) P Q hp Finset.univ
  · rw [prior1655 d Z p i]
    exact u

theorem double1655 (p : Plan d G) (i : I → Alphabet d)
    {e : ℝ} (he : e ≤ (batch G:ℝ) * p.out.mass * (G:ℝ)^(-2:ℝ) / 4) :
    let z := ∑ _ : Fin p.A × I, e
    (z + z) / normalizer (restrictTo d p i) ≤ (Fintype.card I:ℝ) * (G:ℝ)^(-2:ℝ) / 2 := by
  intro z
  have hn : 0 < normalizer (restrictTo d p i) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr p.many) (batch_pos G)) p.out.mass_pos
  rw [div_le_iff₀ hn]
  simp only [z,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,normalizer,restrictTo]
  have hx := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (p.A:ℝ) * Fintype.card I from by positivity)
  linarith only [hx]

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2)) (i : I → Alphabet d)
theorem coverCost1655 (Z : ScaledModel v κ) :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    let u := restrictTo d q.p i
    ∀ P : (Fin q.p.A × I) → Read Z.series (fun _ => u.env),
    (∀ x, (P x).Realizes (fun k =>
      ((b x.1 (i x.2)).body (Z.series.lab k)).comap (fun y => y x))) →
    ∃ c z : Family u.Ω,
      (Finset.univ.sup P).Realizes (fun k => z (Z.series.lab k)) ∧
      (u.background.read Z).Realizes (fun k => c (Z.series.lab k)) ∧
      Covers Z u.env c z (∑ _ : Fin q.p.A × I, phase1503 E r.tree G) := by
  intro q b u P hp
  exact generic1655 d Z q.p i (fun x => (b x.1 (i x.2)).body) (phase1503 E r.tree G)
    (fun x => pieceCode1505 (b x.1 (i x.2))) P hp

theorem phase1655 :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let z := ∑ _ : Fin q.p.A × I, phase1503 E r.tree G
    (z + z) / normalizer (restrictTo d q.p i) ≤
      (Fintype.card I:ℝ) * (G:ℝ)^(-2:ℝ) / 2 := by
  intro q
  exact double1655 d q.p i
    (Erdos366.TwoCuts.tree_bound Module.finrank_pos r.ready r.dep.le r.centered
      (Erdos366.PacketFamily.coord_card E G))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prior1655
#print axioms Erdos366.Skeleton.Neutral.generic1655
#print axioms Erdos366.Skeleton.Neutral.double1655
#print axioms Erdos366.Skeleton.Neutral.coverCost1655
#print axioms Erdos366.Skeleton.Neutral.phase1655
