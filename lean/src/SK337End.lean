import SK336End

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


structure Raw337 (A : Type) where
  x : A
  u : A
  v : A

section
variable {A B : Type} [CommRing A] [CommRing B]

def twist337 (a b : A) (w : Raw337 A) : Raw337 A :=
  ⟨a*b*w.x,a*w.u,b*w.v⟩

/-- Capital letters are independently supplied local conjugate
coefficients. No transmitted variable requires conjugation. -/
def step337 (n : ℕ) (D c C t h H k K : A) (w : Raw337 A) : Raw337 A :=
  ⟨couple335 n c w.x C, t * adjust335 n D c w.x (w.u+h) K,
    t * adjust335 n D c w.x (w.v+k) H⟩

def map337 (φ : A →+* B) (w : Raw337 A) : Raw337 B := ⟨φ w.x,φ w.u,φ w.v⟩

theorem commute337 (φ : A →+* B) (n : ℕ) (D c C t h H k K a b : A) (w : Raw337 A) :
    map337 φ (step337 n D c C t h H k K (twist337 a b w)) =
      step337 n (φ D) (φ c) (φ C) (φ t) (φ h) (φ H) (φ k) (φ K)
        (twist337 (φ a) (φ b) (map337 φ w)) := by
  simp [map337,step337,twist337,adjust335,couple335,poly335]

end

variable {α : Type} {l : Filter α} {n : α → ℕ} {D : α → ℂ}
  {w : α → Raw337 ℂ} {s : State294}

def tracks337 (l : Filter α) (w : α → Raw337 ℂ) (s : State294) : Prop :=
  Tendsto (fun j => (w j).x) l (𝓝 s.x) ∧
  Tendsto (fun j => (w j).u) l (𝓝 s.u) ∧
  Tendsto (fun j => (w j).v) l (𝓝 s.v)

theorem spin337 (h : tracks337 l w s) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    tracks337 l (fun j => twist337 a b (w j)) (spin294 s a b ha hb) :=
  ⟨h.1.const_mul (a*b),h.2.1.const_mul a,h.2.2.const_mul b⟩

theorem advance337 (hw : tracks337 l w s) (hn : Tendsto n l atTop)
    (hd : Tendsto D l (𝓝 0)) (c h k : ℂ) (hc : ‖c‖ < 1) :
    tracks337 l (fun j => step337 (n j) (D j) c (star c) (Real.sqrt (1-‖c‖^2) : ℂ)
      h (star h) k (star k) (w j)) (step294 s c h k hc) := by
  have hx : ‖c*s.x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) s.inside.le).trans_lt hc
  have hx' := (paired336 hn (tendsto_const_nhds (x:=c)) hw.1 hx (hw.2.1.add_const h) (tendsto_const_nhds (x:=star c)) hd).2
  let t : ℂ := Real.sqrt (1-‖c‖^2)
  have hu := (paired336 hn (tendsto_const_nhds (x:=c)) hw.1 hx (hw.2.1.add_const h) (tendsto_const_nhds (x:=star k)) hd).1.const_mul t
  have hv := (paired336 hn (tendsto_const_nhds (x:=c)) hw.1 hx (hw.2.2.add_const k) (tendsto_const_nhds (x:=star h)) hd).1.const_mul t
  rw [← mul_div_assoc] at hu hv
  exact ⟨hx',hu,hv⟩

local notation "size[" r "]" => 2*((r:ℕ)+1)
variable {m : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω size[m])

def act337 (n : ℕ) (D ω : ℂ) (d : Link295) (w : Raw337 ℂ)
    (j : Fin size[m]) : Raw337 ℂ :=
  step337 n D d.c (star d.c) (Real.sqrt (1-‖d.c‖^2) : ℂ) d.h (star d.h) d.k (star d.k)
    (twist337 (ω^j.val) (ω^j.val) (twist337 d.a d.b w))

def run337 (n : ℕ) (D ω : ℂ) (s : State294) : (ds : List Link295) →
    (Fin ds.length → Fin size[m]) → Raw337 ℂ
  | [],_ => ⟨s.x,s.u,s.v⟩
  | d::ds,p => act337 (m:=m) n D ω d (run337 n D ω s ds (fun i => p i.succ)) (p 0)

theorem list337 (hn : Tendsto n l atTop) (hd : Tendsto D l (𝓝 0)) (s : State294)
    (ds : List Link295) (p : Fin ds.length → Fin size[m]) :
    tracks337 l (fun j => run337 (n j) (D j) ω s ds p) (run295 hw s ds p) := by
  induction ds with
  | nil =>
    simp only [run337,run295]
    exact ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  | cons d ds ih =>
    have hs := ih (fun i => p i.succ)
    have hω := unit294 hw (p 0)
    simp only [run337,run295]
    exact advance337 (spin337 (spin337 hs d.ha d.hb) hω hω) hn hd d.c d.h d.k d.hc


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Raw337
#print axioms Erdos366.Skeleton.Neutral.twist337
#print axioms Erdos366.Skeleton.Neutral.step337
#print axioms Erdos366.Skeleton.Neutral.map337
#print axioms Erdos366.Skeleton.Neutral.commute337
#print axioms Erdos366.Skeleton.Neutral.tracks337
#print axioms Erdos366.Skeleton.Neutral.spin337
#print axioms Erdos366.Skeleton.Neutral.advance337
#print axioms Erdos366.Skeleton.Neutral.act337
#print axioms Erdos366.Skeleton.Neutral.run337
#print axioms Erdos366.Skeleton.Neutral.list337
