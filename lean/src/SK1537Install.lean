import SK1537Tap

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TwoCuts
open scoped BigOperators NumberField
set_option maxHeartbeats 4900000
set_option maxRecDepth 16500

omit [IsGalois ℚ E]
open Erdos366.QuotientTerm Erdos366.RingGate
open Global366.GainLink.Packet

variable (sys : WindowPrice.System E)
    {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
    {Q : Type} [Finite Q] [AddCommGroup Q]
    (q : (Fin (batch G) → 𝓞 E) → Q) (code : Q → 𝓞 E)
    (h w : ℝ)

theorem cellPrice1537 {J : Sector} {tag' : L → Sector}
    (a : Erdos366.Skeleton.Calibration.Piece E L G J tag')
    (ho : J = rootSector t) (ht : tag' = tag) (ha : HEq a (piece1505 b))
    (hi : Function.Injective code)
    (lower : ∀ Z : ScaledModel sys.v₀ 0, Z.testPrice.SameTaps sys.C →
      Asymptotic.const Z.U w ≤ Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual Z b.B b.body)
        (fun _ y => q (fun k => coeff1501 δ k (b.out y))) h) :
    sys.C.cost a.taps + w - phase1503 E t G ≤ sys.C.cost
      (a.taps + Test.tap ⟨.full J,fun y => code (q (fun k => a.value k y)),
        fun _ _ r => congrArg code (congrArg q (funext fun k => a.typed k r)),0⟩ h) := by
  subst J tag'
  have h₀ := eq_of_heq ha
  subst a
  obtain ⟨⟨Z,hZ⟩⟩ := sys.C_transfer'.nonempty
  have typed : b.B.Typed (rootSector t) (fun y => q (fun k => coeff1501 δ k (b.out y))) :=
    fun _ _ r => congrArg q (funext fun k => (piece1505 b).typed k r)
  have price := chargeTap1537 Z (pieceCode1505 b) typed code hi h w (lower Z hZ)
  rw [hZ (piece1505 b).only,hZ ((Test.all_add _ _ _).mpr
    ⟨(piece1505 b).only,Test.all_tap _ _ _⟩)] at price
  exact price

theorem installed1537 (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    (ho : p.out = rootSector t) (ht : p.tag = tag) (ha : HEq (p.pkt a c) (piece1505 b))
    (hi : Function.Injective code)
    (lower : ∀ Z : ScaledModel sys.v₀ 0, Z.testPrice.SameTaps sys.C →
      Asymptotic.const Z.U w ≤ Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual Z b.B b.body)
        (fun _ y => q (fun k => coeff1501 δ k (b.out y))) h) :
    sys.C.cost (tapped d p a c) + w - phase1503 E t G ≤ sys.C.cost
      (tapped d p a c + Test.tap (tap266 d p a c q code) h) := by
  obtain ⟨⟨Z,hZ⟩⟩ := sys.C_transfer'.nonempty
  let D := Test.tap (tap266 d p a c q code) h
  have base : (tapped d p a c).read Z = (p.pkt a c).taps.read Z := by
    simp only [tapped, Test.read_add, Test.read_sum, Test.read_tap,
      Tap.read_zero, Finset.sup_bot, sup_bot_eq]
  have taps : (tapped d p a c).Taps := by
    simp only [tapped, Test.Taps, Test.all_add, Test.all_sum, Test.all_tap, implies_true, and_true]
    exact (p.pkt a c).only
  have obs : D.Taps := Test.all_tap _ _ _
  have left : sys.C.cost (tapped d p a c) = sys.C.cost (p.pkt a c).taps :=
    (hZ taps).symm.trans ((Z.testPrice_congr base).trans (hZ (p.pkt a c).only))
  have right : sys.C.cost (tapped d p a c + D) = sys.C.cost ((p.pkt a c).taps + D) := by
    rw [← hZ ((Test.all_add _ _ _).mpr ⟨taps,obs⟩),
        ← hZ ((Test.all_add _ _ _).mpr ⟨(p.pkt a c).only,obs⟩)]
    exact Z.testPrice_congr (by rw [Test.read_add, Test.read_add, base])
  rw [left,right]
  exact cellPrice1537 sys b q code h w (p.pkt a c) ho ht ha hi lower

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cellPrice1537
#print axioms Erdos366.Skeleton.Neutral.installed1537
