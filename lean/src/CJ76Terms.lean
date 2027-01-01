import CJ76Lists

namespace Erdos366.ReadingGate
/- Circuit constructors.
The two input groups and the output group of each gate may all differ.
The common floor is zero and Shares is used at each gate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J B C : Sector} {h : ℝ}

/-- Semantics of a floor-zero term. An evaluation is a freely obtained
realization, but the uniqueness rule applies to any two realizations.
The comparison of prices is a consequence, not an input here. -/
structure Formula (Γ : Ctx T P) (G : α → Type)
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] (J : Sector) where
  value : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)],
    Ctx T Q → (∀ i, Q i → P i) → (∀ i, Q i → G i) → Prop
  floor : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i} {x : ∀ i, Q i → G i},
    Γ.Ext Δ j → value Δ j x → Floor Δ J x
  extend : ∀ {Q D : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i} {x : ∀ i, Q i → G i},
    value Δ j x → Δ.Ext Ξ l → value Ξ (fun i => j i ∘ l i) (fun i => x i ∘ l i)
  agree : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i} {x y : ∀ i, Q i → G i},
    Γ.Ext Δ j → value Δ j x → value Δ j y → ∀ r : ℝ,
      (canonical Δ).At (up r) (port Δ x - port Δ y)
  realize : ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i}, Γ.Ext Δ j →
    ∃ (D : α → Type) (_ : ∀ i, Finite (D i)) (_ : ∀ i, Nonempty (D i))
      (Ξ : Ctx T D) (l : ∀ i, D i → Q i) (b : Asymptotic u) (x : ∀ i, D i → G i),
      FreePath Δ Ξ l b ∧ value Ξ (fun i => j i ∘ l i) x

/-- A bounded probe on any additive image of a realized term. -/
def inspectTerm (f : Formula Γ G J) (a : Test T G J h) : Reading Γ where
  holds Δ j b := ∃ x, f.value Δ j x ∧ b = point a x
  extend := by
    intro Q D _ _ _ _ Δ Ξ j l b w e
    obtain ⟨x,hx,rfl⟩ := w
    exact ⟨_,f.extend hx e,rfl⟩
  same := by
    intro Q _ _ Δ j b c e v w
    obtain ⟨x,hx,rfl⟩ := v
    obtain ⟨y,hy,rfl⟩ := w
    exact project_price a (f.floor e hx).1 (f.floor e hy).1 (f.agree e hx hy h)
  realize := by
    intro Q _ _ Δ j e
    obtain ⟨D,_,_,Ξ,l,b,x,path,v⟩ := f.realize e
    exact ⟨D,_,_,Ξ,l,b,point a x,path,x,v,rfl⟩

/-- A whole ordered tree is already a formula, with the same semantics
used by earlier projection schedules. -/
def treeFormula {β δ : Type} {t : Tree β δ} {z : β → ∀ i, P i → G i}
    {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t) (m : δ → ∀ i, G i →+ G i →+ G i) :
    Formula Γ G (rootSector t) where
  value Δ j x := Stable Δ I m (pull z j) t x
  floor := by intro Q _ _ Δ j x _ y; exact y.1
  extend := by intro Q D _ _ _ _ Δ Ξ j l x hx e; exact stable_pull hx e
  agree := by
    intro Q _ _ Δ j x y e hx hy r
    exact port_comparison ht (stocks_pull hz e) hx hy r
  realize := by
    intro Q _ _ Δ j e
    exact evaluate hd ht (stocks_pull hz e) m

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J B C : Sector} {h : ℝ}

/-- A leaf at the common floor. -/
def leafTerm {x : ∀ i, P i → G i} (z : Floor Γ J x) : Formula Γ G J where
  value _ j v := v = fun i => x i ∘ j i
  floor := by
    intro Q _ _ Δ j v e r
    subst v
    exact floor_pull z e
  extend := by intro Q D _ _ _ _ Δ Ξ j l v r _; subst v; rfl
  agree := by
    intro Q _ _ Δ j v w _ hv hw r
    subst v w
    rw [sub_self]
    exact World.at_zero
  realize := by
    intro Q _ _ Δ j _
    exact ⟨Q,_,_,Δ,fun _ => id,0,_,.start,rfl⟩

/-- The value itself is unchanged on enlarging its permissible sector. -/
def widen (f : Formula Γ G J) (jI : J ≤ I) : Formula Γ G I where
  value := f.value
  floor := by
    intro Q _ _ Δ j v e r
    have a := f.floor e r
    exact ⟨a.1.mono fun _ h => h.mono jI,a.2⟩
  extend := f.extend
  agree := f.agree
  realize := f.realize

variable {H K : α → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Finite (K i)] [∀ i, AddCommGroup (K i)]

/-- Two terms may use unrelated groups and separate evaluations. Pairing
and postcomposition can be iterated for any finite binary expression. -/
def linearPair (f : Formula Γ G J) (g : Formula Γ H J)
    (m : ∀ i, G i × H i →+ K i) : Formula Γ K J where
  value Δ j z := ∃ x y, f.value Δ j x ∧ g.value Δ j y ∧
    z = fun i a => m i (x i a,y i a)
  floor := by
    intro Q _ _ Δ j v e r
    obtain ⟨x,y,hx,hy,rfl⟩ := r
    have a := f.floor e hx
    have b := g.floor e hy
    refine ⟨?_,(a.2.pair b.2).map (fun i => m i)⟩
    filter_upwards [a.1,b.1] with i h k
    intro s t eq
    dsimp only
    rw [h eq,k eq]
  extend := by
    intro Q D _ _ _ _ Δ Ξ j l v r e
    obtain ⟨x,y,hx,hy,rfl⟩ := r
    exact ⟨_,_,f.extend hx e,g.extend hy e,rfl⟩
  agree := by
    intro Q _ _ Δ j v w e hv hw r
    obtain ⟨x,y,hx,hy,rfl⟩ := hv
    obtain ⟨x',y',hx',hy',rfl⟩ := hw
    have h := ((f.agree e hx hx' r).pair (g.agree e hy hy' r)).map (fun i => m i)
    apply h.congr
    refine .of_forall fun i => ?_
    funext ω
    exact map_sub (m i) (port Δ x i ω,port Δ y i ω) (port Δ x' i ω,port Δ y' i ω)
  realize := by
    intro Q _ _ Δ j e
    obtain ⟨D,_,_,Ξ,l,b,x,p,hx⟩ := f.realize e
    obtain ⟨R,_,_,Ω,k,c,y,q,hy⟩ := g.realize (e.trans (extends_free p))
    have a := f.extend hx (extends_free q)
    exact ⟨R,_,_,Ω,fun i => l i ∘ k i,b+c,_,compose p q,_,y,a,hy,rfl⟩

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J B C : Sector} {h : ℝ}

variable {H K : α → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Finite (K i)] [∀ i, AddCommGroup (K i)]

variable {W : World T}

/-- Input groups may differ from each other and from the target. -/
def cross (W : World T) (m : ∀ i, G i →+ H i →+ K i) (a : W.Val G) (b : W.Val H) : W.Val K :=
  fun i w => m i (a i w) (b i w)

omit [∀ i, Finite (G i)] [∀ i, Finite (H i)] [∀ i, Finite (K i)] in
theorem floor_cross {x : ∀ i, Q i → G i} {y : ∀ i, Q i → H i} (ib : B ≤ I) (ic : C ≤ I)
    (hx : Floor Δ B x) (hy : Floor Δ C y) (m : ∀ i, G i →+ H i →+ K i) :
    Floor Δ I (fun i z => m i (x i z) (y i z)) := by
  constructor
  · filter_upwards [hx.1,hy.1] with i ax ay
    intro v w e
    dsimp only
    rw [ax.mono ib e,ay.mono ic e]
  · exact (hx.2.pair hy.2).map (fun i z => m i z.1 z.2)

theorem cross_floor {y : W.Val G} {z : W.Val H}
    (b : B ≤ I) (c : C ≤ I) (m : ∀ i, G i →+ H i →+ K i)
    (ty : W.Has (Probe.tap 0 : Probe T B G) y) (tz : W.Has (Probe.tap 0 : Probe T C H) z) :
    W.Has (Probe.tap 0 : Probe T I K) (cross W m y z) := by
  obtain ⟨ty,fy⟩ := World.has_tap.mp ty
  obtain ⟨tz,fz⟩ := World.has_tap.mp tz
  let g : ∀ i, G i → H i → K i := fun i a d => m i a d
  exact World.has_tap.mpr ⟨(ty.mono b).map₂ (tz.mono c) g,fy.map₂ fz g⟩

/-- The estimate used for ordered multiplication trees, now with
different groups on all three wires. The mask argument is unchanged. -/
theorem cross_step {a a' : W.Val G} {b b' : W.Val H} {y z : W.Val K} {r : ℝ}
    (l : B ≤ I) (k : C ≤ I) (j : J ≤ I) (g : Shares B C J)
    (m : ∀ i, G i →+ H i →+ K i) (hr : 0 ≤ r) (rh : r ≤ h)
    (ha : W.Has (Probe.tap 0 : Probe T B G) a) (ha' : W.Has (Probe.tap 0 : Probe T B G) a')
    (hb : W.Has (Probe.tap 0 : Probe T C H) b) (hb' : W.Has (Probe.tap 0 : Probe T C H) b')
    (da : W.At (up (3*r)) (a-a')) (db : W.At (up (3*r)) (b-b'))
    (py : Piece W I J h (cross W m a b) y) (pz : Piece W I J h (cross W m a' b') z) :
    W.At (up r) (y-z) := by
  have first : W.Has (Probe.mask J 0 (up (3*r/3)) : Probe T I K)
      (cross W m a' b' - cross W m a b) := by
    have rev : W.At (up (3*r)) (a'-a) := by simpa only [neg_sub] using da.neg
    have rev' : W.At (up (3*r)) (b'-b) := by simpa only [neg_sub] using db.neg
    exact raw_change m l k j g (by positivity) ha'.typed ha.typed hb'.typed hb.typed
      (World.has_tap.mp ha').2 (World.has_tap.mp ha).2
      (World.has_tap.mp hb').2 (World.has_tap.mp hb).2 rev rev'
  rw [show 3*r/3=r by ring] at first
  have cut : W.Has (Probe.mask J (up 0) (up (min r h)) : Probe T I K)
      (cross W m a' b' - z) := by
    rw [up_zero,min_eq_left rh]
    exact pz.2.mono (Probe.mask_mono j (fun t _ => by simpa only [temp_up] using rh))
  have e := transmit j py.1.typed pz.1.typed first py.2 cut
  rwa [min_eq_left rh] at e

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J B C : Sector} {h : ℝ}

variable {H K : α → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Finite (K i)] [∀ i, AddCommGroup (K i)]

/-- A gate keeps the input formulas as part of the realization. Fragment
congruence must persist under further extensions of this assignment. -/
def Cut (Δ : Ctx T Q) (I J : Sector) (m : ∀ i, G i →+ H i →+ K i)
    (x : ∀ i, Q i → G i) (y : ∀ i, Q i → H i) (z : ∀ i, Q i → K i) : Prop :=
  Floor Δ J z ∧
  ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Ξ : Ctx T D} {l : ∀ i, D i → Q i}, Δ.Ext Ξ l →
    Fragment (canonical Ξ) I J
      (cross (canonical Ξ) m (port Ξ (fun i => x i ∘ l i)) (port Ξ (fun i => y i ∘ l i)))
      (port Ξ (fun i => z i ∘ l i))

variable {m : ∀ i, G i →+ H i →+ K i} {x x' : ∀ i, Q i → G i}
    {y y' : ∀ i, Q i → H i} {z z' : ∀ i, Q i → K i}

omit [∀ i, Finite (G i)] [∀ i, Finite (H i)] in
theorem keep_cut (r : Cut Δ I J m x y z) (e : Δ.Ext Ξ l) :
    Cut Ξ I J m (fun i => x i ∘ l i) (fun i => y i ∘ l i) (fun i => z i ∘ l i) := by
  refine ⟨floor_pull r.1 e,?_⟩
  intro R _ _ Ω j a
  exact r.2 (e.trans a)

omit [∀ i, Finite (G i)] [∀ i, Finite (H i)] in
theorem make_cut {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ib : B ≤ I) (ic : C ≤ I) (ij : J ≤ I)
    (hx : Floor Δ B x) (hy : Floor Δ C y) (m : ∀ i, G i →+ H i →+ K i) :
    let w := fun i p => m i (x i p) (y i p)
    Δ.Supplies (chip T K I J d) w ∧
      Cut (Δ.att (chip T K I J d) w) I J m (fun i => x i ∘ Prod.fst)
        (fun i => y i ∘ Prod.fst) (get Q T K I J d) := by
  intro w
  have prod := floor_cross ib ic hx hy m
  have e := Δ.att_ext (chip T K I J d) w
  obtain ⟨g,s⟩ := node_floor (d := d) Δ w I J
  refine ⟨chip_free ij prod,g,?_⟩
  intro D _ _ Ξ l u
  let v := fun i q => w i (l i q).1
  let t := fun i => get Q T K I J d i ∘ l i
  exact fragment_port (x := v) (y := t) hd ij (floor_pull g u) (prod.1.ext (e.trans u)) (s.ext u)

theorem same_cut (ib : B ≤ I) (ic : C ≤ I) (ij : J ≤ I) (s : Shares B C J)
    (hx : Floor Δ B x) (hx' : Floor Δ B x') (hy : Floor Δ C y) (hy' : Floor Δ C y')
    (a : Cut Δ I J m x y z) (b : Cut Δ I J m x' y' z')
    (dx : ∀ r, (canonical Δ).At (up r) (port Δ x - port Δ x'))
    (dy : ∀ r, (canonical Δ).At (up r) (port Δ y - port Δ y')) (r : ℝ) :
    (canonical Δ).At (up r) (port Δ z - port Δ z') := by
  let c := max r 0
  have u := floor_has hx
  have u' := floor_has hx'
  have v := floor_has hy
  have v' := floor_has hy'
  have p := at_height ij (cross_floor ib ic m u v) (a.2 Δ.ext_refl) c
  have q := at_height ij (cross_floor ib ic m u' v') (b.2 Δ.ext_refl) c
  have w := cross_step ib ic ij s m (le_max_right r 0) le_rfl u u' v v'
    (dx (3*c)) (dy (3*c)) p q
  exact w.cool (fun t => by simpa only [temp_up] using (show r ≤ c from le_max_left _ _))

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J B C : Sector} {h : ℝ}

variable {H K : α → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Finite (K i)] [∀ i, AddCommGroup (K i)]

/-- Inputs can themselves contain gates, homomorphisms and sector
enlargements. The fresh gate is installed after both inputs are ready. -/
def joinGate {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ib : B ≤ I) (ic : C ≤ I) (ij : J ≤ I) (sh : Shares B C J)
    (f : Formula Γ G B) (g : Formula Γ H C)
    (m : ∀ i, G i →+ H i →+ K i) : Formula Γ K J where
  value Δ j z := ∃ x y, f.value Δ j x ∧ g.value Δ j y ∧ Cut Δ I J m x y z
  floor := by
    intro Q _ _ Δ j z _ r
    obtain ⟨_,_,_,_,hz⟩ := r
    exact hz.1
  extend := by
    intro Q D _ _ _ _ Δ Ξ j l z r e
    obtain ⟨x,y,hx,hy,hz⟩ := r
    exact ⟨_,_,f.extend hx e,g.extend hy e,keep_cut hz e⟩
  agree := by
    intro Q _ _ Δ j z w e hz hw r
    obtain ⟨x,y,hx,hy,c⟩ := hz
    obtain ⟨x',y',hx',hy',c'⟩ := hw
    exact same_cut ib ic ij sh (f.floor e hx) (f.floor e hx') (g.floor e hy)
      (g.floor e hy') c c' (f.agree e hx hx') (g.agree e hy hy') r
  realize := by
    intro Q _ _ Δ j e
    obtain ⟨D,_,_,Ξ,l,b,x,p,hx⟩ := f.realize e
    have u := e.trans (extends_free p)
    obtain ⟨R,_,_,Ω,k,c,y,q,hy⟩ := g.realize u
    have v := extends_free q
    have a := f.extend hx v
    have b' := u.trans v
    obtain ⟨ok,cut⟩ := make_cut hd ib ic ij (f.floor b' a) (g.floor b' hy) m
    have ex := Ω.att_ext (chip T K I J d) (fun i z => m i (x i (k i z)) (y i z))
    have aa := f.extend a ex
    have bb := g.extend hy ex
    have path := FreePath.push (compose p q) ok
    exact ⟨_,_,_,_,_,_,_,path,_,_,aa,bb,cut⟩

end

end Erdos366.ReadingGate
