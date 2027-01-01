import BZ77Angles
namespace Erdos366.DriftGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.SameGate
open scoped Classical Topology

/-- Endpoint pairs for the two closed intervals. The two children need
not choose the weights of one common triple when propagating requirements. -/
def leftBand (B J C : Sector) : Set ℝ :=
  Set.Icc ((C.lo-J.hi)/(C.lo-B.lo)) ((C.hi-J.lo)/(C.hi-B.hi))

def rightBand (B J C : Sector) : Set ℝ :=
  Set.Icc ((J.lo-B.hi)/(C.hi-B.hi)) ((J.hi-B.lo)/(C.lo-B.lo))

theorem fraction_le {a b c d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hac : a ≤ c) (hdb : d ≤ b) :
    a/(a+b) ≤ c/(c+d) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul hac hdb hd.le (ha.le.trans hac)]

/-- Coverage of every realized weight. Both ends are attained, at the
triples (B.lo,J.hi,C.lo) and (B.hi,J.lo,C.hi), in opposite orders. -/
theorem extrema {B J C : Sector} (s : Shares B C J)
    {x y z : ℝ} (hx : x ∈ B) (hy : y ∈ J) (hz : z ∈ C) :
    (z-y)/(z-x) ∈ leftBand B J C ∧ (y-x)/(z-x) ∈ rightBand B J C := by
  obtain ⟨x₁,x₂⟩ := Sector.mem_iff.mp hx
  obtain ⟨y₁,y₂⟩ := Sector.mem_iff.mp hy
  obtain ⟨z₁,z₂⟩ := Sector.mem_iff.mp hz
  have l := s.1
  have r := s.2.1
  have a (x y z : ℝ) : z-y + (y-x) = z-x := by ring
  have b (x y z : ℝ) : y-x + (z-y) = z-x := by ring
  have pair (u v w t : ℝ) (hu : 0 < u) (ht : 0 < t)
      (huw : u ≤ w) (htv : t ≤ v) :
      u/(u+v) ≤ w/(w+t) ∧ t/(t+w) ≤ v/(v+u) :=
    ⟨fraction_le hu ht huw htv,fraction_le ht hu htv huw⟩
  have q := pair (C.lo-J.hi) (J.hi-B.lo) (z-y) (y-x)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have p := pair (z-y) (y-x) (C.hi-J.lo) (J.lo-B.hi)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [a,b] at q p
  exact ⟨⟨q.1,p.1⟩,⟨p.2,q.2⟩⟩

/-- Uniform control, with a check that the two intervals cover the
actual common-frame ratios at every slope triple. -/
def Envelope (η : ℝ) (B J C : Sector) : Prop :=
    (∀ x ∈ B, ∀ y ∈ J, ∀ z ∈ C,
      (z-y)/(z-x) ∈ leftBand B J C ∧ (y-x)/(z-x) ∈ rightBand B J C) ∧
    (∀ w ∈ leftBand B J C, Step η w) ∧ (∀ w ∈ rightBand B J C, Step η w)

theorem envelope {η : ℝ} {J B C : Sector} (hη : 0 < η) (hl : η ≤ 1/64)
    (hj : J ≤ ambient) (s : Shares B C J) (h : Window (η^2/2) J)
    (l : Child η (-η) J B) (r : Child η η J C) : Envelope η B J C := by
  have lo (T : Sector) : T.lo ∈ T := Sector.mem_iff.mpr ⟨le_rfl,T.lt.le⟩
  have hi (T : Sector) : T.hi ∈ T := Sector.mem_iff.mpr ⟨T.lt.le,le_rfl⟩
  have a := both_steps hη hl hj h l r (lo B) (hi J) (lo C)
  have b := both_steps hη hl hj h l r (hi B) (lo J) (hi C)
  exact ⟨fun _ x _ y _ z => extrema s x y z,fun _ w => step_between a.1 b.1 w.1 w.2,
    fun _ w => step_between b.2 a.2 w.1 w.2⟩

variable {β : Type}

def Envelopes (η : ℝ) : Tree β Unit → Prop
  | .leaf _ _ => True
  | .node J _ l r => Envelope η (rootSector l) J (rootSector r) ∧
      Envelopes η l ∧ Envelopes η r

theorem all_envelopes {η : ℝ} {t u : Tree β Unit}
    (hη : 0 < η) (hl : η ≤ 1/64) (m : Matches η t u) (ord : Ordered ambient u)
    (hj : Window (η^2/2) (rootSector u)) : Envelopes η u := by
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => exact True.intro
    | node => contradiction
  | node _ _ _ _ L R =>
    cases u with
    | leaf => contradiction
    | node J _ l r =>
      let θ := (arctan J.lo + arctan J.hi)/2
      exact ⟨envelope hη hl ord.1 ord.2.1 hj m.1 m.2.1,
        L m.2.2.1 ord.2.2.1 ⟨θ,-η,m.1⟩, R m.2.2.2 ord.2.2.2 ⟨θ,η,m.2.1⟩⟩

end
end Erdos366.DriftGate
