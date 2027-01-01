import SK1764All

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


open Erdos366.MarkerFee
open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.ShadowField Erdos366.FiniteShadow Erdos366.PacketFamily
open Erdos366.RawPacket Erdos366.ShadowHeight Erdos366.SourceCost
open Erdos366.RingGate Erdos366.ShadowGate Erdos366.SameGate
open Real Module

variable {X Y : Type} {A : Env X} {tag : L → Sector} {t : Tree L Unit}
  {δ : 𝓞 E} {I : Sector} {K : ℝ}

open OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField
set_option maxHeartbeats 1040000
set_option maxRecDepth 15000

def built1778 [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (D : Erdos366.TwoCuts.Leaves E G tag A)
    (δ : 𝓞 E) (I : Sector) (t : Tree L Unit) (B : Env Y) (j : Y → X)
    (b : Erdos366.TwoCuts.Family Y) (out : Y → Extension (batch G) δ) : Prop :=
  let f := Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)
  ∃ (p : Erdos366.QuotientTerm.Path A B) (v : Y → Vec (Erdos366.PacketFamily.Coord E G))
    (a : L → ℝ) (r : Design),
    Erdos366.BaseChange.Layout I (Erdos366.ShadowGate.slack G) (Erdos366.ShadowGate.cap t G)
      (fun _ : Unit => coordinates f) r (leaf_map D) t p v ∧
    Inputs A (leaf_map D) a t ∧ j = p.back ∧
    b = (fun P => p.body (tap P 0 id) 1) ∧ out = fun y => f (v y)

omit [IsGalois ℚ E] in
theorem build1778 [Fintype X] [Nonempty X] (D : Erdos366.TwoCuts.Leaves E G tag A)
    (δ : 𝓞 E) (ck : Control E K) (hg : 4 ≤ log G)
    (ht : Ordered I t) (lab : labels tag t) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (j : Y → X)
      (b : Erdos366.TwoCuts.Family Y) (out : Y → Extension (batch G) δ),
      Formed (fun _ : Unit => D) δ I t B j b (fun y _ => out y) ∧
      sharp1552 K D t out ∧ uniform1764 j ∧ built1778 D δ I t B j b out := by
  have hS : 1 ≤ Erdos366.ShadowGate.slack G := one_le_pow₀ (show 1 ≤ log G by linarith only [hg])
  have hH : 0 ≤ Erdos366.ShadowGate.cap t G := by
    unfold Erdos366.ShadowGate.cap Erdos366.ShadowGate.marker
    positivity
  let a := fun l => leafLoss G K + least1552 D l
  let f := Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)
  have hx : ∀ _ : Unit, Inputs A (leaf_map D) a t := fun _ => tightInputs1552 D ck lab
  have init := Erdos366.PacketFamily.start E A f I (Erdos366.ShadowGate.slack G)
    (Erdos366.ShadowGate.cap t G) t (fun _ : Unit => leaf_map D) (fun _ => a)
  obtain ⟨Y,fy,ny,B,p,v,r,layout,h⟩ := add_packet init hS hH ht
    (show () ∉ (∅ : Finset Unit) from Finset.notMem_empty _) (hx ())
  erw [show insert () (∅ : Finset Unit) = Finset.univ by ext u; simp] at h
  refine ⟨Y,fy,ny,B,p.back,fun P => p.body (tap P 0 id) 1,fun y => f (v y),
    ⟨fun _ => a,fun _ => v,?_,rfl⟩,?_,layout1764 layout,⟨p,v,a,r,layout,hx (),rfl,rfl,rfl⟩⟩
  · convert h using 1 <;> try rfl
    funext k
    cases k
    simp only [Function.update_self]
  intro s p hp ho hlog bd w hw y i σ
  have hb := (h.2.2.2.1 () (Finset.mem_univ ())).2 y
  simp only [Function.update_self] at hb
  dsimp only [f]
  rw [coeffTable1501]
  apply (Erdos366.ShadowField.output ck (batch_positive G) s hp ho bd
    (a := a) (t := t) (v := v y) hb i σ).trans
  apply exp_le_exp.mpr
  have bound := totalMono1552
    (a := least1552 D) (b := fun l => 3*(log G)^3 + w l)
    (fun l => (minimal1552 D l).2 (hw l)) t
  rw [Erdos366.FiniteShadow.shift] at bound
  unfold a
  rw [Erdos366.FiniteShadow.shift]
  have hp₀ := Erdos366.SameGate.polylog (e := finrank ℚ E) (nodes t) s ck.pos
    (show 1 ≤ log G by linarith only [hg]) hlog
  unfold gateLoss at hp₀
  linarith only [bound,hp₀]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.built1778
#print axioms Erdos366.Skeleton.Neutral.build1778
