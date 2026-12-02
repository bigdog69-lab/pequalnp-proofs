import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127678__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end

theorem sliceEnd {u R T} : ∀ a ∈ ([] : List SliceD), SliceProp u R T a := fun _ h => by cases h
theorem sliceCons {u R T a as} (ha : SliceProp u R T a) (hs : ∀ z ∈ as, SliceProp u R T z) : ∀ z ∈ a :: as, SliceProp u R T z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact ha
  · exact hs z h

def w0 : Nat := 14757395258967641292
def w1 : Nat := 17361641481138401520
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446744069414584320
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18446462603027742720
def w6 : Nat := 14757170082422194176
def w7 : Nat := 4919131752989213764
def w8 : Nat := 67555025218437360
def w9 : Nat := 3472540227093983472
def w10 : Nat := 17361376567555522560
def w11 : Nat := 9838263505978427528
def w12 : Nat := 13889313184910721216
def w13 : Nat := 13889101254044418048
def w14 : Nat := 18413248040372076424
def w15 : Nat := 18432388630850633676
def w16 : Nat := 18422818335611355050
def w17 : Nat := 3472328296227680304
def w18 : Nat := 57421771435671756
def w19 : Nat := 14738254668489084040
def w20 : Nat := 11574427654092267680
def w21 : Nat := 17348130476094714048
def w22 : Nat := 12731870419501494448
def w23 : Nat := 14699973487531969536
def w24 : Nat := 18446744070223098096
def w25 : Nat := 14703351238792891404
def w26 : Nat := 868082074056920076
def w27 : Nat := 3674993371882992384
def w28 : Nat := 18429010879589711808
def w29 : Nat := 18446744070223048752
def w30 : Nat := 14770906264011328764
def w31 : Nat := 18377781652132396810
def w32 : Nat := 18446744071705233544
def w33 : Nat := 18442521884633399280
def w34 : Nat := 723401728380766730
def w35 : Nat := 17294086455919964160
def w36 : Nat := 868294004923223244
def w37 : Nat := 8102099357864587376
def w38 : Nat := 17651002172490708212
def w39 : Nat := 13455342791504362234
def w40 : Nat := 18446744072837188608
def w41 : Nat := 9982802564410378762
def w42 : Nat := 18446744072378953904
def w43 : Nat := 14974187289516638208
def w44 : Nat := 13902824189954408688
def w45 : Nat := 5787213827046133840
def w46 : Nat := 68680942305411316
def w47 : Nat := 3526372316402430192
def w48 : Nat := 9838113388281462784
def w49 : Nat := 18446744072846101640
def w50 : Nat := 18446744073692839680
def w51 : Nat := 6124988953138320640
def w52 : Nat := 18446744072109465760
def w53 : Nat := 9869789184413698296
def w54 : Nat := 17330115802703130752
def w55 : Nat := 6144129543616877892
def w56 : Nat := 18432107379212156928
def w57 : Nat := 18432387754677305088
def w58 : Nat := 18446744073441177600
def w59 : Nat := 13455272147882261178
def w60 : Nat := 12731941063123595504
def w61 : Nat := 17339123139398922400
def w62 : Nat := 17578393774649966592
def w63 : Nat := 18085043209519168250
def w64 : Nat := 54044020174749888
def w65 : Nat := 4340410370284600380
def w66 : Nat := 12320347724212513530
def w67 : Nat := 264913582878960
def w68 : Nat := 18229723555195321596
def w69 : Nat := 11596945995831746800
def w70 : Nat := 18394107449893519172
def w71 : Nat := 14754017507706719424
def w72 : Nat := 17723071912712929280
def w73 : Nat := 17347865768670265344
def w74 : Nat := 14178673876263027908
def w75 : Nat := 17940362863843014904
def w76 : Nat := 18446744073456906480
def w77 : Nat := 14974203843129114624
def w78 : Nat := 8574984534393648896
def w79 : Nat := 18378344610675883788
def w80 : Nat := 18429010054955990784
def w81 : Nat := 18446744073451663520
def w82 : Nat := 12252792698994076170
def w83 : Nat := 70932776479359228
def w84 : Nat := 12288259087233755784
def w85 : Nat := 13775712468136176
def w86 : Nat := 17348129651460993024
def w87 : Nat := 13513256877861419912
def w88 : Nat := 5497853135693827148
def w89 : Nat := 3688729501932519408
def w90 : Nat := 31525678435270768
def w91 : Nat := 4042322160
def w92 : Nat := 18413247456256524032
def w93 : Nat := 18420003542893920160
def w94 : Nat := 18446744073449566336
def w95 : Nat := 47851476196393130
def w96 : Nat := 14178457530170343424
def w97 : Nat := 3675556330426479362
def w98 : Nat := 18413810449159749386
def w99 : Nat := 9982943851654580874
def w100 : Nat := 18442240478376099840
def w101 : Nat := 14702225321705917448
def w102 : Nat := 4539697694678990592
def w103 : Nat := 18446744072850558156
def w104 : Nat := 4278255360
def w105 : Nat := 14468034567615334600
def w106 : Nat := 18428729679490842624
def w107 : Nat := 14753792382700879872
def w108 : Nat := 13511829677408496
def w109 : Nat := 13511005043687472
def w110 : Nat := 3490342969619263600
def w111 : Nat := 18229710309516177648
def w112 : Nat := 18446744073701752712
def w113 : Nat := 1080880403494997760
def w114 : Nat := 4968672104816067828
def w115 : Nat := 4340622301150903548
def w116 : Nat := 17216961135462248174
def w117 : Nat := 70369817935872250
def w118 : Nat := 1084258154755919628
def w119 : Nat := 13310591802206107832
def w120 : Nat := 12321567108377804800
def w121 : Nat := 868068828377776128
def w122 : Nat := 14757183328101338124
def w123 : Nat := 17307597460963651632
def w124 : Nat := 18446515585744318512
def w125 : Nat := 18158790778715962368
def w126 : Nat := 4919056694140731392
def w127 : Nat := 18388478689092370416
def w128 : Nat := 13902613083721826544
def w129 : Nat := 18216212550151634124
def w130 : Nat := 18446744071705198592
def w131 : Nat := 8608480565726806016
def w132 : Nat := 9291067801709084912
def w133 : Nat := 14767528512750406896
def w134 : Nat := 13902612052929675264
def w135 : Nat := 18446744069430313200
def w136 : Nat := 18388477864458649392
def w137 : Nat := 18084767257870336000
def w138 : Nat := 13522827173100698538
def w139 : Nat := 17709549861013353924
def w140 : Nat := 8594125124872206148
def w141 : Nat := 18413810998915563402
def w142 : Nat := 4289396650
def w143 : Nat := 12297641735351828480
def w144 : Nat := 3689573991236825328
def w145 : Nat := 12249977906276641280
def w146 : Nat := 6076574518398440532
def w147 : Nat := 18229445395933298688
def w148 : Nat := 17650732843681447936
def w149 : Nat := 14467813806296268800
def w150 : Nat := 15728880
def w151 : Nat := 9857404096456984780
def w152 : Nat := 12658122850304700330
def w153 : Nat := 17650997757264326896
def w154 : Nat := 69806859392385272
def w155 : Nat := 18446744070559908932
def w156 : Nat := 17330115252947316736
def w157 : Nat := 14954993707731570570
def w158 : Nat := 12153149036796881064
def w159 : Nat := 9871608910517829632
def w160 : Nat := 9856278179370010824
def w161 : Nat := 14770680881307451392
def w162 : Nat := 9869638585680396288
def w163 : Nat := 1083695196212432650
def w164 : Nat := 49540351826854064
def w165 : Nat := 1148435428713435120
def w166 : Nat := 225176545447116
def w167 : Nat := 18446744072378970352
def w168 : Nat := 18446744069417730288
def w169 : Nat := 16204198715729174752
def w170 : Nat := 18446656872988520624
def w171 : Nat := 3675217672255110912
def w172 : Nat := 18431262713763659720
def w173 : Nat := 1084522862180368332
def w174 : Nat := 3435973836
def w175 : Nat := 2459565876494606882
def w176 : Nat := 17654379923751630080
def w177 : Nat := 67553994426286080
def w178 : Nat := 11596769043179110400
def w179 : Nat := 22518341739479120
def w180 : Nat := 17940089119807373312
def w181 : Nat := 17582321230185296896
def w182 : Nat := 4287168392
def w183 : Nat := 13310662445828208888
def w184 : Nat := 14738254118733270024
def w185 : Nat := 2459715994191571626
def w186 : Nat := 57420895262343168
def w187 : Nat := 19140590478557252
def w188 : Nat := 9290926033428545536
def w189 : Nat := 45036683478958240
def w190 : Nat := 18442520853841248000
def w191 : Nat := 4543075445939912460
def w192 : Nat := 17564306556793713600
def w193 : Nat := 821047536
def w194 : Nat := 8102240645108789488
def w195 : Nat := 18446744072513697976
def w196 : Nat := 18446744072648442048
def w197 : Nat := 8391601336461096180
def w198 : Nat := 18446744072277895850
def w199 : Nat := 14769780346924354808
def w200 : Nat := 18446744070840669440
def w201 : Nat := 17564094625927410432
def w202 : Nat := 14106118461138862080
def w203 : Nat := 4919273040233415876
def w204 : Nat := 3684563667122271010
def w205 : Nat := 17216698429492559872
def w206 : Nat := 3377751260921868
def w207 : Nat := 11577242446809702570
def w208 : Nat := 12731676149540716544
def w209 : Nat := 18430136796676685764
def w210 : Nat := 13811061947366031274
def w211 : Nat := 4539908800911572736
def w212 : Nat := 13522901939891404714
def w213 : Nat := 18432951804142485504
def w214 : Nat := 4195941955474750202
def w215 : Nat := 18226345803934399728
def w216 : Nat := 11578931322440163504
def w217 : Nat := 3459028397416574976
def w218 : Nat := 14770681912099602672
def w219 : Nat := 13527405908887011328
def w220 : Nat := 18446744072850505728
def w221 : Nat := 14969981657539415808
def w222 : Nat := 18446744072110514352
def w223 : Nat := 18446744072547400442
def w224 : Nat := 3688504376926679856
def w225 : Nat := 13835269164735971328
def w226 : Nat := 9847833801217706154
def w227 : Nat := 14771525306237779968
def w228 : Nat := 922126094231669964
def w229 : Nat := 3472275313511104512
def w230 : Nat := 3617229403222899450
def w231 : Nat := 70932724939751664
def w232 : Nat := 18378344559136276224
def w233 : Nat := 4955161099772380356
def w234 : Nat := 9259542123273814144
def w235 : Nat := 11574251045037015040
def w236 : Nat := 6866968313454157644
def w237 : Nat := 18410996206198128512
def w238 : Nat := 18446744069417730096
def w239 : Nat := 17723060866057041396
def w240 : Nat := 17362220992485851136
def w241 : Nat := 18216198479838769152
def w242 : Nat := 12718359414457806976
def w243 : Nat := 264707424448704
def w244 : Nat := 5714873652877459456
def w245 : Nat := 4278910730
def w246 : Nat := 3708489404357017600
def w247 : Nat := 4543287376806215628
def w248 : Nat := 18446744073695985648
def w249 : Nat := 13527405883117207546
def w250 : Nat := 15986934255957377024
def w251 : Nat := 17721934948970067440
def w252 : Nat := 16927600444109941482
def w253 : Nat := 4629771061636907072
def w254 : Nat := 17577817561837401072
def w255 : Nat := 17216886076613765802
def w256 : Nat := 13892690936171643084
def w257 : Nat := 17365598692207165440
def w258 : Nat := 18396359284067467084
def w259 : Nat := 14736002834315136128
def w260 : Nat := 55169937261723844
def w261 : Nat := 18432951589394120654
def w262 : Nat := 14901859258551110154
def w263 : Nat := 13871298511519137920
def w264 : Nat := 4551519824092217130
def w265 : Nat := 15982242639840564480
def w266 : Nat := 14915938461998386944
def w267 : Nat := 723578337436019370
def w268 : Nat := 4553420630588981232
def w269 : Nat := 9856127786795139072
def w270 : Nat := 18424507211241815984
def w271 : Nat := 18446744073703325600
def w272 : Nat := 18070969245931993800
def w273 : Nat := 4254277713131092746
def w274 : Nat := 18446744072635858944
def w275 : Nat := 18446744073658236144
def w276 : Nat := 18446744072837136384
def w277 : Nat := 18446744069425070240
def w278 : Nat := 18378345435309604812
def w279 : Nat := 4541949528852938504
def w280 : Nat := 18446744073584310408
def w281 : Nat := 211930866303168
def w282 : Nat := 18446744069427167424
def w283 : Nat := 8608480566867674112
def w284 : Nat := 18446744069426118832
def w285 : Nat := 3689292520605548544
def w286 : Nat := 14954782051743174410
def w287 : Nat := 4340609055471759600
def w288 : Nat := 52355419422195962
def w289 : Nat := 18446744072513714424
def w290 : Nat := 17361641477111808240
def w291 : Nat := 18446687779573189836
def w292 : Nat := 4957412933946328268
def w293 : Nat := 18384537154654240546
def w294 : Nat := 14699749187159851008
def w295 : Nat := 17293822573129236480
def w296 : Nat := 16203951463051821056
def w297 : Nat := 6848390681519087370
def w298 : Nat := 9277556796665397440
def w299 : Nat := 9857253686702243840
def w300 : Nat := 15402545749803718080
def w301 : Nat := 12315844055864617706
def w302 : Nat := 18443084903306428416
def w303 : Nat := 14973359357260730112
def w304 : Nat := 13455254486976735914
def w305 : Nat := 18388477658300219136
def w306 : Nat := 14703352063426612428
def w307 : Nat := 5479980024424352972
def w308 : Nat := 15402404187681608960
def w309 : Nat := 8444519714426779120
def w310 : Nat := 13811132316110225322
def w311 : Nat := 14716862243836578876
def w312 : Nat := 66992066674950382
def w313 : Nat := 17506321826814554866
def w314 : Nat := 15046755950319947984
def w315 : Nat := 14719114078010526788
def w316 : Nat := 3038287259199220266
def w317 : Nat := 17908837185407744136
def w318 : Nat := 13524516048731159472
def w319 : Nat := 6510615555426900570
def w320 : Nat := 14970193588405718976
def w321 : Nat := 13369548
def w322 : Nat := 18446744073444323376
def w323 : Nat := 1084258103216312064
def w324 : Nat := 18420002855699152640
def w325 : Nat := 18446744072109424640
def w326 : Nat := 18446744070223036416
def w327 : Nat := 17361641479259324656
def w328 : Nat := 4290838464
def w329 : Nat := 8608480567605882880
def w330 : Nat := 18446744072648392704
def w331 : Nat := 808513776
def w332 : Nat := 18446744073693495050
def w333 : Nat := 18446744069417791728
def w334 : Nat := 5714803009255374848
def w335 : Nat := 3132816122
def w336 : Nat := 71777214293606640
def w337 : Nat := 17361429550272098352
def w338 : Nat := 3617008641903833650
def w339 : Nat := 13906834177581318144
def w340 : Nat := 9946914504871414282
def w341 : Nat := 8575134067975061248
def w342 : Nat := 18384537738769792938
def w343 : Nat := 3526583422635012336
def w344 : Nat := 9847684267636293802
def w345 : Nat := 922337200464252108
def w346 : Nat := 2319530761288458480
def w347 : Nat := 4593741714853740480
def w348 : Nat := 868293180289502220
def w349 : Nat := 1012762419733073422
def w350 : Nat := 17072280789786094828
def w351 : Nat := 10127624197330734220
def w352 : Nat := 18082228416801733360
def w353 : Nat := 5832250510525092080
def w354 : Nat := 18229670572478745804
def w355 : Nat := 1081144286285725440
def w356 : Nat := 1593859840
def w357 : Nat := 12943542831852598176
def w358 : Nat := 4195730024608447034
def w359 : Nat := 14612714913291487946
def w360 : Nat := 3508357643010846896
def w361 : Nat := 18446744071570489472
def w362 : Nat := 15408221703705526272
def w363 : Nat := 18162168529976884236
def w364 : Nat := 11565420317396476032
def w365 : Nat := 17343626807746818224
def w366 : Nat := 15046614663075745872
def w367 : Nat := 54043195541028864
def w368 : Nat := 14703126886881165312
def w369 : Nat := 12320159733493923840
def w370 : Nat := 18446744073441116160
def w371 : Nat := 18446744073705422784
def w372 : Nat := 18446744070235631856
def w373 : Nat := 9273053128317501616
def w374 : Nat := 18446744072837975052
def w375 : Nat := 2863311530
def w376 : Nat := 4293984240
def w377 : Nat := 18446744072837712904
def w378 : Nat := 18197071959673076872
def w379 : Nat := 1107620934052741120
def w380 : Nat := 18446744070231437488
def w381 : Nat := 3678371123143914252
def w382 : Nat := 12302421286629079802
def w383 : Nat := 18446744073701752576
def w384 : Nat := 9869639616472547568
def w385 : Nat := 8431007884749370624
def w386 : Nat := 18446744070219952128
def w387 : Nat := 12297829382462548490
def w388 : Nat := 14757395258955058188
def w389 : Nat := 32652145278058740
def w390 : Nat := 881805009966910716
def w391 : Nat := 14751765948410678520

def maskExtras (words : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, digits =>
    if digits == 0 then [] else
    let base := words.size + 1
    words[(digits % base) - 1]?.getD 0 :: maskExtras words fuel (digits / base)

def maskCommon (words : Array Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | i :: rest, mask =>
    let tail := maskCommon words rest (mask >>> 1)
    if mask % 2 == 1 then words[i]?.getD 0 :: tail else tail

def maskInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h :: t => if x ≤ h then x :: h :: t else h :: maskInsert x t

def maskSorted : List Nat → List Nat
  | [] => []
  | x :: xs => maskInsert x (maskSorted xs)

def maskRows (words : Array Nat) (frequent codes : List Nat) : List (List Nat) :=
  codes.map (fun code =>
    let extra := maskExtras words 16 (code >>> frequent.length)
    maskSorted (maskCommon words frequent code ++ extra))

def bankRows (words : Array Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.map (fun row => row.map (fun i => words[i]?.getD 0))

theorem wireMaskSize (words : Array Nat) (common codes : List Nat) : (maskRows words common codes).length = codes.length := by simp only [maskRows,List.length_map]
theorem wireBankSize (words : Array Nat) (rows : List (List Nat)) : (bankRows words rows).length = rows.length := by simp only [bankRows,List.length_map]

def hLocate (a : Array Nat) (key mask : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => a[lo]?.getD 0
  | f+1, lo, hi =>
    if lo >= hi then a[lo]?.getD 0 else
    let mid := (lo+hi)/2
    if key <= (a[mid]?.getD 0) % mask then hLocate a key mask f lo mid else hLocate a key mask f (mid+1) hi

def hBlock (a : Array Nat) (depth wide mask esc word : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, pos =>
    if pos <= depth then [] else
    let window := (word >>> (pos-depth)) % mask
    let entry := hLocate a window mask 12 0 (a.size-1) / mask
    let next := pos - (entry % 32)
    let value := entry / 32
    if value == esc then
      let e := next-wide
      ((word >>> e) % esc) :: hBlock a depth wide mask esc word fuel e
    else value :: hBlock a depth wide mask esc word fuel next

def hExpand (a : Array Nat) (depth wide mask esc : Nat) (words : List Nat) : List Nat :=
  words.flatMap (fun x => hBlock a depth wide mask esc (x <<< depth) 32 (Nat.log2 x+depth))

def q0T : Nat := 8246779703540740722
def q0R : List Nat := [0,1,2]
def q0E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0)]
theorem q0B : baseOK q0T q0R q0E = true := by decide +kernel
def q0Z : List SliceD := []
theorem q0Zok : ∀ a ∈ q0Z, SliceProp true q0R q0T a := sliceEnd
def q0C : List (Nat × List (Nat × Nat × Nat)) := []
def q0t : Tabs := (q0C.map (mkCut true q0Z),[],[[]],[1,4,5,6],[0,2,3,7])
theorem q0tp : TabsP true q0R q0T q0t := mkTabsP (cutsGood q0Zok (by decide +kernel)) (by decide +kernel)
def q0PM : List Nat := [2,16,32,64]
def q0QM : List Nat := [1,4,8,128]
def q0C16 := toC16 q0t.cuts
def q0K16 := toC16 (q0t.kws.map mkKwM)
theorem q0cfg : DagCfg true q0R q0T q0E q0t 0 0 15 4 4 16 4369 65535 q0PM q0QM q0C16 q0K16 := mkDagCfg q0B q0tp (by decide +kernel)
def q0P : List (List Nat) := []
def q0W : Array Nat := #[w4,w0,w1]
def q0d2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q0l2 : LevelN true q0T 2 q0d2 := levelStep_fast (nl := 0) (nx := []) [] q0cfg (LevelN_nil true q0T 1) rfl rfl (by decide +kernel)
theorem q0L : LowN true q0R q0T 3 := lowSearch q0B q0l2 (by decide +kernel)

def q1T : Nat := 7378697629483820646
def q1R : List Nat := [0,1]
def q1E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3)]
theorem q1B : baseOK q1T q1R q1E = true := by decide +kernel
def q1Z : List SliceD := []
theorem q1Zok : ∀ a ∈ q1Z, SliceProp true q1R q1T a := sliceEnd
def q1C : List (Nat × List (Nat × Nat × Nat)) := []
def q1t : Tabs := (q1C.map (mkCut true q1Z),[],[[]],[1,2],[0,3])
theorem q1tp : TabsP true q1R q1T q1t := mkTabsP (cutsGood q1Zok (by decide +kernel)) (by decide +kernel)
def q1PM : List Nat := [2,4]
def q1QM : List Nat := [1,8]
def q1C16 := toC16 q1t.cuts
def q1K16 := toC16 (q1t.kws.map mkKwM)
theorem q1cfg : DagCfg true q1R q1T q1E q1t 0 0 3 2 2 4 5 15 q1PM q1QM q1C16 q1K16 := mkDagCfg q1B q1tp (by decide +kernel)
def q1P : List (List Nat) := []
def q1W : Array Nat := #[w4,w0]
def q1d2 : List (List Nat) := [[w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q1l2 : LevelN true q1T 2 q1d2 := levelStep_fast (nl := 0) (nx := []) [] q1cfg (LevelN_nil true q1T 1) rfl rfl (by decide +kernel)
theorem q1L : LowN true q1R q1T 3 := lowSearch q1B q1l2 (by decide +kernel)

def q2T : Nat := 5063812098665367110
def q2R : List Nat := [0,1,2]
def q2E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,1,5)]
theorem q2B : baseOK q2T q2R q2E = true := by decide +kernel
theorem q2s0 : SliceProp true q2R q2T (15,3,[0,1],false) := mkSlice (w := 0) q2B q1B q1L (by decide +kernel)
def q2Z : List SliceD := [(15,3,[0,1],false)]
theorem q2Zok : ∀ a ∈ q2Z, SliceProp true q2R q2T a := (sliceCons q2s0 sliceEnd)
def q2C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q2t : Tabs := (q2C.map (mkCut true q2Z),[],[[]],[1,2,6],[0,3,4,5,7])
theorem q2tp : TabsP true q2R q2T q2t := mkTabsP (cutsGood q2Zok (by decide +kernel)) (by decide +kernel)
def q2PM : List Nat := [2,4,64]
def q2QM : List Nat := [1,8,16,32,128]
def q2C16 := toC16 q2t.cuts
def q2K16 := toC16 (q2t.kws.map mkKwM)
theorem q2cfg : DagCfg true q2R q2T q2E q2t 1 1 31 3 5 32 1057 32767 q2PM q2QM q2C16 q2K16 := mkDagCfg q2B q2tp (by decide +kernel)
def q2P : List (List Nat) := [[0]]
def q2W : Array Nat := #[w4,w0,w1]
def q2d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q2l3 : LevelN true q2T 3 q2d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q2cfg (LevelN_nil true q2T 2) rfl rfl (by decide +kernel)
theorem q2L : LowN true q2R q2T 4 := lowSearch q2B q2l3 (by decide +kernel)

def q3T : Nat := 7234017283807667300
def q3R : List Nat := [0,1,2]
def q3E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1)]
theorem q3B : baseOK q3T q3R q3E = true := by decide +kernel
theorem q3s0 : SliceProp true q3R q3T (240,3,[0,1],false) := mkSlice (w := 4) q3B q1B q1L (by decide +kernel)
def q3Z : List SliceD := [(240,3,[0,1],false)]
theorem q3Zok : ∀ a ∈ q3Z, SliceProp true q3R q3T a := (sliceCons q3s0 sliceEnd)
def q3C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q3t : Tabs := (q3C.map (mkCut true q3Z),[],[[]],[2,5,6],[0,1,3,4,7])
theorem q3tp : TabsP true q3R q3T q3t := mkTabsP (cutsGood q3Zok (by decide +kernel)) (by decide +kernel)
def q3PM : List Nat := [4,32,64]
def q3QM : List Nat := [1,2,8,16,128]
def q3C16 := toC16 q3t.cuts
def q3K16 := toC16 (q3t.kws.map mkKwM)
theorem q3cfg : DagCfg true q3R q3T q3E q3t 1 1 31 3 5 32 1057 32767 q3PM q3QM q3C16 q3K16 := mkDagCfg q3B q3tp (by decide +kernel)
def q3P : List (List Nat) := [[0]]
def q3W : Array Nat := #[w4,w0,w1]
def q3d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q3l3 : LevelN true q3T 3 q3d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q3cfg (LevelN_nil true q3T 2) rfl rfl (by decide +kernel)
theorem q3L : LowN true q3R q3T 4 := lowSearch q3B q3l3 (by decide +kernel)

def q4T : Nat := 4928139089685005412
def q4R : List Nat := [0,1,2,3]
def q4E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1),(3,5,13)]
theorem q4B : baseOK q4T q4R q4E = true := by decide +kernel
theorem q4s0 : SliceProp true q4R q4T (61680,4,[0,1,3],false) := mkSlice (w := 4) q4B q2B q2L (by decide +kernel)
theorem q4s1 : SliceProp true q4R q4T (255,4,[0,1,2],false) := mkSlice (w := 0) q4B q3B q3L (by decide +kernel)
def q4Z : List SliceD := [(61680,4,[0,1,3],false),(255,4,[0,1,2],false)]
theorem q4Zok : ∀ a ∈ q4Z, SliceProp true q4R q4T a := (sliceCons q4s0 (sliceCons q4s1 sliceEnd))
def q4C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q4t : Tabs := (q4C.map (mkCut true q4Z),[],[[]],[2,5,6,10,14],[0,1,3,4,7,8,9,11,12,13,15])
theorem q4tp : TabsP true q4R q4T q4t := mkTabsP (cutsGood q4Zok (by decide +kernel)) (by decide +kernel)
def q4PM : List Nat := [4,32,64,1024,16384]
def q4QM : List Nat := [1,2,8,16,128,256,512,2048,4096,8192,32768]
def q4C16 := toC16 q4t.cuts
def q4K16 := toC16 (q4t.kws.map mkKwM)
theorem q4cfg : DagCfg true q4R q4T q4E q4t 2 2 2047 5 11 2048 17600780175361 36028797018963967 q4PM q4QM q4C16 q4K16 := mkDagCfg q4B q4tp (by decide +kernel)
def q4P : List (List Nat) := [[0,1]]
def q4W : Array Nat := #[w4,w0,w1,w2]
def q4d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q4l4 : LevelN true q4T 4 q4d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,1,1,0,0,0,0,0] q4cfg (LevelN_nil true q4T 3) rfl rfl (by decide +kernel)
theorem q4L : LowN true q4R q4T 5 := lowSearch q4B q4l4 (by decide +kernel)

def q5T : Nat := 12442509728149187756
def q5R : List Nat := [0,1,2]
def q5E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6)]
theorem q5B : baseOK q5T q5R q5E = true := by decide +kernel
def q5Z : List SliceD := []
theorem q5Zok : ∀ a ∈ q5Z, SliceProp true q5R q5T a := sliceEnd
def q5C : List (Nat × List (Nat × Nat × Nat)) := []
def q5t : Tabs := (q5C.map (mkCut true q5Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem q5tp : TabsP true q5R q5T q5t := mkTabsP (cutsGood q5Zok (by decide +kernel)) (by decide +kernel)
def q5PM : List Nat := [4,8,32,128]
def q5QM : List Nat := [1,2,16,64]
def q5C16 := toC16 q5t.cuts
def q5K16 := toC16 (q5t.kws.map mkKwM)
theorem q5cfg : DagCfg true q5R q5T q5E q5t 0 0 15 4 4 16 4369 65535 q5PM q5QM q5C16 q5K16 := mkDagCfg q5B q5tp (by decide +kernel)
def q5P : List (List Nat) := []
def q5W : Array Nat := #[w4,w0,w1]
def q5d2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q5l2 : LevelN true q5T 2 q5d2 := levelStep_fast (nl := 0) (nx := []) [] q5cfg (LevelN_nil true q5T 1) rfl rfl (by decide +kernel)
theorem q5L : LowN true q5R q5T 3 := lowSearch q5B q5l2 (by decide +kernel)

def q6T : Nat := 13811624905909518252
def q6R : List Nat := [0,1,2,3]
def q6E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,8,0)]
theorem q6B : baseOK q6T q6R q6E = true := by decide +kernel
theorem q6s0 : SliceProp true q6R q6T (21845,3,[1,2,3],false) := mkSlice (w := 0) q6B q0B q0L (by decide +kernel)
theorem q6s1 : SliceProp true q6R q6T (255,3,[0,1,2],false) := mkSlice (w := 0) q6B q5B q5L (by decide +kernel)
def q6Z : List SliceD := [(21845,3,[1,2,3],false),(255,3,[0,1,2],false)]
theorem q6Zok : ∀ a ∈ q6Z, SliceProp true q6R q6T a := (sliceCons q6s0 (sliceCons q6s1 sliceEnd))
def q6C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q6t : Tabs := (q6C.map (mkCut true q6Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,15],[0,1,4,6,14])
theorem q6tp : TabsP true q6R q6T q6t := mkTabsP (cutsGood q6Zok (by decide +kernel)) (by decide +kernel)
def q6PM : List Nat := [4,8,32,128,256,512,1024,2048,4096,8192,32768]
def q6QM : List Nat := [1,2,16,64,16384]
def q6C16 := toC16 q6t.cuts
def q6K16 := toC16 (q6t.kws.map mkKwM)
theorem q6cfg : DagCfg true q6R q6T q6E q6t 2 2 31 11 5 32 1162219258676257 36028797018963967 q6PM q6QM q6C16 q6K16 := mkDagCfg q6B q6tp (by decide +kernel)
def q6P : List (List Nat) := [[0,2,3,1]]
def q6W : Array Nat := #[w0,w1,w4,w2,w45,w15]
def q6d3 : List (List Nat) := maskRows q6W [0,1,4] [39,219]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q6l3 : LevelN true q6T 3 q6d3 := levelStep_fast (nl := 0) (nx := []) [] q6cfg (LevelN_nil true q6T 2) rfl rfl (by decide +kernel)
def q6x3 := toC16 q6d3
theorem q6n3 : 2 = q6d3.length := rfl
def q6d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q6l4 : LevelN true q6T 4 q6d4 := levelStep_fast (nl := 2) (nx := q6x3) [0,2,3,1] q6cfg q6l3 q6n3 rfl (by decide +kernel)
theorem q6L : LowN true q6R q6T 5 := lowSearch q6B q6l4 (by decide +kernel)

def q7T : Nat := 11863788345444574372
def q7R : List Nat := [0,1,2]
def q7E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,2,6)]
theorem q7B : baseOK q7T q7R q7E = true := by decide +kernel
theorem q7s0 : SliceProp true q7R q7T (204,3,[0,2],true) := mkSlice (w := 2) q7B q1B q1L (by decide +kernel)
def q7Z : List SliceD := [(204,3,[0,2],true)]
theorem q7Zok : ∀ a ∈ q7Z, SliceProp true q7R q7T a := (sliceCons q7s0 sliceEnd)
def q7C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q7t : Tabs := (q7C.map (mkCut true q7Z),[],[[]],[2,5,7],[0,1,3,4,6])
theorem q7tp : TabsP true q7R q7T q7t := mkTabsP (cutsGood q7Zok (by decide +kernel)) (by decide +kernel)
def q7PM : List Nat := [4,32,128]
def q7QM : List Nat := [1,2,8,16,64]
def q7C16 := toC16 q7t.cuts
def q7K16 := toC16 (q7t.kws.map mkKwM)
theorem q7cfg : DagCfg true q7R q7T q7E q7t 1 1 31 3 5 32 1057 32767 q7PM q7QM q7C16 q7K16 := mkDagCfg q7B q7tp (by decide +kernel)
def q7P : List (List Nat) := [[0]]
def q7W : Array Nat := #[w4,w0,w1]
def q7d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q7l3 : LevelN true q7T 3 q7d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q7cfg (LevelN_nil true q7T 2) rfl rfl (by decide +kernel)
theorem q7L : LowN true q7R q7T 4 := lowSearch q7B q7l3 (by decide +kernel)

def q8T : Nat := 13809373071735570340
def q8R : List Nat := [0,1,2,3]
def q8E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,2,6),(3,8,0)]
theorem q8B : baseOK q8T q8R q8E = true := by decide +kernel
theorem q8s0 : SliceProp true q8R q8T (21845,3,[1,2,3],false) := mkSlice (w := 0) q8B q0B q0L (by decide +kernel)
theorem q8s1 : SliceProp true q8R q8T (204,3,[0,2],true) := mkSlice (w := 2) q8B q1B q1L (by decide +kernel)
theorem q8s2 : SliceProp true q8R q8T (52428,4,[0,2,3],true) := mkSlice (w := 2) q8B q2B q2L (by decide +kernel)
theorem q8s3 : SliceProp true q8R q8T (255,4,[0,1,2],false) := mkSlice (w := 0) q8B q7B q7L (by decide +kernel)
def q8Z : List SliceD := [(21845,3,[1,2,3],false),(204,3,[0,2],true),(52428,4,[0,2,3],true),(255,4,[0,1,2],false)]
theorem q8Zok : ∀ a ∈ q8Z, SliceProp true q8R q8T a := (sliceCons q8s0 (sliceCons q8s1 (sliceCons q8s2 (sliceCons q8s3 sliceEnd))))
def q8C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[])]
def q8t : Tabs := (q8C.map (mkCut true q8Z),[],[[]],[2,5,7,8,9,10,11,12,13,15],[0,1,3,4,6,14])
theorem q8tp : TabsP true q8R q8T q8t := mkTabsP (cutsGood q8Zok (by decide +kernel)) (by decide +kernel)
def q8PM : List Nat := [4,32,128,256,512,1024,2048,4096,8192,32768]
def q8QM : List Nat := [1,2,8,16,64,16384]
def q8C16 := toC16 q8t.cuts
def q8K16 := toC16 (q8t.kws.map mkKwM)
theorem q8cfg : DagCfg true q8R q8T q8E q8t 4 4 63 10 6 64 18300341342965825 1152921504606846975 q8PM q8QM q8C16 q8K16 := mkDagCfg q8B q8tp (by decide +kernel)
def q8P : List (List Nat) := [[0,2,1,5,4,3,6]]
def q8W : Array Nat := #[w1,w4,w2,w0,w7,w45,w63,w70]
def q8d3 : List (List Nat) := maskRows q8W [4,0,1] [71,459]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l3 : LevelN true q8T 3 q8d3 := levelStep_fast (nl := 0) (nx := []) [] q8cfg (LevelN_nil true q8T 2) rfl rfl (by decide +kernel)
def q8x3 := toC16 q8d3
theorem q8n3 : 2 = q8d3.length := rfl
def q8d4 : List (List Nat) := maskRows q8W [1,0,2] [47,351,471]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l4 : LevelN true q8T 4 q8d4 := levelStep_fast (nl := 2) (nx := q8x3) [0,0,4,3,1,5,3,1,5] q8cfg q8l3 q8n3 rfl (by decide +kernel)
def q8x4 := toC16 q8d4
theorem q8n4 : 3 = q8d4.length := rfl
def q8d5 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q8l5 : LevelN true q8T 5 q8d5 := levelStep_fast (nl := 3) (nx := q8x4) (decHints q8P 13 [16239418273352066110,1]) q8cfg q8l4 q8n4 rfl (by decide +kernel)
theorem q8L : LowN true q8R q8T 6 := lowSearch q8B q8l5 (by decide +kernel)

def q9T : Nat := 11866040179618522284
def q9R : List Nat := [0,1,2,3]
def q9E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,3,11)]
theorem q9B : baseOK q9T q9R q9E = true := by decide +kernel
theorem q9s0 : SliceProp true q9R q9T (52428,4,[0,2,3],true) := mkSlice (w := 2) q9B q3B q3L (by decide +kernel)
theorem q9s1 : SliceProp true q9R q9T (65280,4,[0,1,2],false) := mkSlice (w := 8) q9B q7B q7L (by decide +kernel)
def q9Z : List SliceD := [(52428,4,[0,2,3],true),(65280,4,[0,1,2],false)]
theorem q9Zok : ∀ a ∈ q9Z, SliceProp true q9R q9T a := (sliceCons q9s0 (sliceCons q9s1 sliceEnd))
def q9C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def q9t : Tabs := (q9C.map (mkCut true q9Z),[],[[]],[2,3,5,7,10,13,15],[0,1,4,6,8,9,11,12,14])
theorem q9tp : TabsP true q9R q9T q9t := mkTabsP (cutsGood q9Zok (by decide +kernel)) (by decide +kernel)
def q9PM : List Nat := [4,8,32,128,1024,8192,32768]
def q9QM : List Nat := [1,2,16,64,256,512,2048,4096,16384]
def q9C16 := toC16 q9t.cuts
def q9K16 := toC16 (q9t.kws.map mkKwM)
theorem q9cfg : DagCfg true q9R q9T q9E q9t 2 2 511 7 9 512 18049651735527937 9223372036854775807 q9PM q9QM q9C16 q9K16 := mkDagCfg q9B q9tp (by decide +kernel)
def q9P : List (List Nat) := [[0,1]]
def q9W : Array Nat := #[w4,w0,w1,w2]
def q9d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q9l4 : LevelN true q9T 4 q9d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,1,1,0,0] q9cfg (LevelN_nil true q9T 3) rfl rfl (by decide +kernel)
theorem q9L : LowN true q9R q9T 5 := lowSearch q9B q9l4 (by decide +kernel)

def q10T : Nat := 13816943243654309036
def q10R : List Nat := [0,1,2,3,4]
def q10E : List (Nat × Nat × Nat) := [(0,5,4),(1,2,0),(2,2,6),(3,3,11),(4,16,0)]
theorem q10B : baseOK q10T q10R q10E = true := by decide +kernel
theorem q10s0 : SliceProp true q10R q10T (5570645,3,[1,2,4],false) := mkSlice (w := 0) q10B q0B q0L (by decide +kernel)
theorem q10s1 : SliceProp true q10R q10T (3435973836,5,[0,2,3,4],true) := mkSlice (w := 2) q10B q4B q4L (by decide +kernel)
theorem q10s2 : SliceProp true q10R q10T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) q10B q8B q8L (by decide +kernel)
theorem q10s3 : SliceProp true q10R q10T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q10B q9B q9L (by decide +kernel)
def q10Z : List SliceD := [(5570645,3,[1,2,4],false),(3435973836,5,[0,2,3,4],true),(4278255360,6,[0,1,2,4],false),(65535,5,[0,1,2,3],false)]
theorem q10Zok : ∀ a ∈ q10Z, SliceProp true q10R q10T a := (sliceCons q10s0 (sliceCons q10s1 (sliceCons q10s2 (sliceCons q10s3 sliceEnd))))
def q10C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[]),(3,[])]
def q10t : Tabs := (q10C.map (mkCut true q10Z),[],[[]],[2,3,5,7,10,13,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31],[0,1,4,6,8,9,11,12,14,22,30])
theorem q10tp : TabsP true q10R q10T q10t := mkTabsP (cutsGood q10Zok (by decide +kernel)) (by decide +kernel)
def q10PM : List Nat := [4,8,32,128,1024,8192,32768,65536,131072,262144,524288,1048576,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,2147483648]
def q10QM : List Nat := [1,2,16,64,256,512,2048,4096,16384,4194304,1073741824]
def q10C16 := toC16 q10t.cuts
def q10K16 := toC16 (q10t.kws.map mkKwM)
theorem q10cfg : DagCfg true q10R q10T q10E q10t 6 6 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) q10PM q10QM q10C16 q10K16 := mkDagCfg q10B q10tp (by decide +kernel)
def q10P : List (List Nat) := [[4,0,5,1,2,3]]
def q10W : Array Nat := #[w4,w0,w1,w2,w5]
def q10h6 : Array Nat := #[2071,43,4172,589,2623]
def q10d6 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q10l6 : LevelN true q10T 6 q10d6 := levelStep_fast (nl := 0) (nx := []) (hExpand q10h6 4 3 16 8 [0x6ab716e3d06ffea80a,0x1a03ffc0]) q10cfg (LevelN_nil true q10T 5) rfl rfl (by decide +kernel)
theorem q10L : LowN true q10R q10T 7 := lowSearch q10B q10l6 (by decide +kernel)

def q11T : Nat := 16493559407081481444
def q11R : List Nat := [0,1,2]
def q11E : List (Nat × Nat × Nat) := [(0,2,3),(1,2,0),(2,5,1)]
theorem q11B : baseOK q11T q11R q11E = true := by decide +kernel
def q11Z : List SliceD := []
theorem q11Zok : ∀ a ∈ q11Z, SliceProp true q11R q11T a := sliceEnd
def q11C : List (Nat × List (Nat × Nat × Nat)) := []
def q11t : Tabs := (q11C.map (mkCut true q11Z),[],[[]],[2,5,6,7],[0,1,3,4])
theorem q11tp : TabsP true q11R q11T q11t := mkTabsP (cutsGood q11Zok (by decide +kernel)) (by decide +kernel)
def q11PM : List Nat := [4,32,64,128]
def q11QM : List Nat := [1,2,8,16]
def q11C16 := toC16 q11t.cuts
def q11K16 := toC16 (q11t.kws.map mkKwM)
theorem q11cfg : DagCfg true q11R q11T q11E q11t 0 0 15 4 4 16 4369 65535 q11PM q11QM q11C16 q11K16 := mkDagCfg q11B q11tp (by decide +kernel)
def q11P : List (List Nat) := []
def q11W : Array Nat := #[w4,w0,w1]
def q11d2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q11l2 : LevelN true q11T 2 q11d2 := levelStep_fast (nl := 0) (nx := []) [] q11cfg (LevelN_nil true q11T 1) rfl rfl (by decide +kernel)
theorem q11L : LowN true q11R q11T 3 := lowSearch q11B q11l2 (by decide +kernel)

def q12T : Nat := 8536140394893047414
def q12R : List Nat := [0,1,2]
def q12E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0)]
theorem q12B : baseOK q12T q12R q12E = true := by decide +kernel
theorem q12s0 : SliceProp true q12R q12T (15,3,[0,1],false) := mkSlice (w := 0) q12B q1B q1L (by decide +kernel)
def q12Z : List SliceD := [(15,3,[0,1],false)]
theorem q12Zok : ∀ a ∈ q12Z, SliceProp true q12R q12T a := (sliceCons q12s0 sliceEnd)
def q12C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q12t : Tabs := (q12C.map (mkCut true q12Z),[],[[]],[1,2,4,5,6],[0,3,7])
theorem q12tp : TabsP true q12R q12T q12t := mkTabsP (cutsGood q12Zok (by decide +kernel)) (by decide +kernel)
def q12PM : List Nat := [2,4,16,32,64]
def q12QM : List Nat := [1,8,128]
def q12C16 := toC16 q12t.cuts
def q12K16 := toC16 (q12t.kws.map mkKwM)
theorem q12cfg : DagCfg true q12R q12T q12E q12t 1 1 7 5 3 8 4681 32767 q12PM q12QM q12C16 q12K16 := mkDagCfg q12B q12tp (by decide +kernel)
def q12P : List (List Nat) := [[0]]
def q12W : Array Nat := #[w4,w0,w1]
def q12d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q12l3 : LevelN true q12T 3 q12d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q12cfg (LevelN_nil true q12T 2) rfl rfl (by decide +kernel)
theorem q12L : LowN true q12R q12T 4 := lowSearch q12B q12l3 (by decide +kernel)

def q13T : Nat := 7957419012188434030
def q13R : List Nat := [0,1,2]
def q13E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7)]
theorem q13B : baseOK q13T q13R q13E = true := by decide +kernel
theorem q13s0 : SliceProp true q13R q13T (240,3,[0,1],false) := mkSlice (w := 4) q13B q1B q1L (by decide +kernel)
def q13Z : List SliceD := [(240,3,[0,1],false)]
theorem q13Zok : ∀ a ∈ q13Z, SliceProp true q13R q13T a := (sliceCons q13s0 sliceEnd)
def q13C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q13t : Tabs := (q13C.map (mkCut true q13Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem q13tp : TabsP true q13R q13T q13t := mkTabsP (cutsGood q13Zok (by decide +kernel)) (by decide +kernel)
def q13PM : List Nat := [2,4,8,32,64]
def q13QM : List Nat := [1,16,128]
def q13C16 := toC16 q13t.cuts
def q13K16 := toC16 (q13t.kws.map mkKwM)
theorem q13cfg : DagCfg true q13R q13T q13E q13t 1 1 7 5 3 8 4681 32767 q13PM q13QM q13C16 q13K16 := mkDagCfg q13B q13tp (by decide +kernel)
def q13P : List (List Nat) := [[0]]
def q13W : Array Nat := #[w4,w0,w1]
def q13d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q13l3 : LevelN true q13T 3 q13d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q13cfg (LevelN_nil true q13T 2) rfl rfl (by decide +kernel)
theorem q13L : LowN true q13R q13T 4 := lowSearch q13B q13l3 (by decide +kernel)

def q14T : Nat := 9182416802816098158
def q14R : List Nat := [0,1,2,3]
def q14E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,3,7),(3,8,0)]
theorem q14B : baseOK q14T q14R q14E = true := by decide +kernel
theorem q14s0 : SliceProp true q14R q14T (61680,4,[0,1,3],false) := mkSlice (w := 4) q14B q12B q12L (by decide +kernel)
theorem q14s1 : SliceProp true q14R q14T (255,4,[0,1,2],false) := mkSlice (w := 0) q14B q13B q13L (by decide +kernel)
def q14Z : List SliceD := [(61680,4,[0,1,3],false),(255,4,[0,1,2],false)]
theorem q14Zok : ∀ a ∈ q14Z, SliceProp true q14R q14T a := (sliceCons q14s0 (sliceCons q14s1 sliceEnd))
def q14C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q14t : Tabs := (q14C.map (mkCut true q14Z),[],[[]],[1,2,3,5,6,8,9,10,11,12,13,14],[0,4,7,15])
theorem q14tp : TabsP true q14R q14T q14t := mkTabsP (cutsGood q14Zok (by decide +kernel)) (by decide +kernel)
def q14PM : List Nat := [2,4,8,32,64,256,512,1024,2048,4096,8192,16384]
def q14QM : List Nat := [1,16,128,32768]
def q14C16 := toC16 q14t.cuts
def q14K16 := toC16 (q14t.kws.map mkKwM)
theorem q14cfg : DagCfg true q14R q14T q14E q14t 2 2 15 12 4 16 18764998447377 281474976710655 q14PM q14QM q14C16 q14K16 := mkDagCfg q14B q14tp (by decide +kernel)
def q14P : List (List Nat) := [[0,1]]
def q14W : Array Nat := #[w4,w0,w1,w2]
def q14d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q14l4 : LevelN true q14T 4 q14d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,1,1] q14cfg (LevelN_nil true q14T 3) rfl rfl (by decide +kernel)
theorem q14L : LowN true q14R q14T 5 := lowSearch q14B q14l4 (by decide +kernel)

def q15T : Nat := 4263285049826884394
def q15R : List Nat := [0,1,2,3]
def q15E : List (Nat × Nat × Nat) := [(0,1,0),(1,5,7),(2,3,7),(3,8,0)]
theorem q15B : baseOK q15T q15R q15E = true := by decide +kernel
def q15Z : List SliceD := []
theorem q15Zok : ∀ a ∈ q15Z, SliceProp true q15R q15T a := sliceEnd
def q15C : List (Nat × List (Nat × Nat × Nat)) := []
def q15t : Tabs := (q15C.map (mkCut true q15Z),[],[[]],[1,3,5,8,9,11,12,13],[0,2,4,6,7,10,14,15])
theorem q15tp : TabsP true q15R q15T q15t := mkTabsP (cutsGood q15Zok (by decide +kernel)) (by decide +kernel)
def q15PM : List Nat := [2,8,32,256,512,2048,4096,8192]
def q15QM : List Nat := [1,4,16,64,128,1024,16384,32768]
def q15C16 := toC16 q15t.cuts
def q15K16 := toC16 (q15t.kws.map mkKwM)
theorem q15cfg : DagCfg true q15R q15T q15E q15t 0 0 255 8 8 256 72340172838076673 18446744073709551615 q15PM q15QM q15C16 q15K16 := mkDagCfg q15B q15tp (by decide +kernel)
def q15P : List (List Nat) := []
def q15W : Array Nat := #[w4,w0,w1,w2]
def q15d3 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q15l3 : LevelN true q15T 3 q15d3 := levelStep_fast (nl := 0) (nx := []) [] q15cfg (LevelN_nil true q15T 2) rfl rfl (by decide +kernel)
theorem q15L : LowN true q15R q15T 4 := lowSearch q15B q15l3 (by decide +kernel)

def q16T : Nat := 2748926567846913574
def q16R : List Nat := [0,1,2]
def q16E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6)]
theorem q16B : baseOK q16T q16R q16E = true := by decide +kernel
theorem q16s0 : SliceProp true q16R q16T (15,3,[0,1],false) := mkSlice (w := 0) q16B q1B q1L (by decide +kernel)
def q16Z : List SliceD := [(15,3,[0,1],false)]
theorem q16Zok : ∀ a ∈ q16Z, SliceProp true q16R q16T a := (sliceCons q16s0 sliceEnd)
def q16C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q16t : Tabs := (q16C.map (mkCut true q16Z),[],[[]],[1,2,5],[0,3,4,6,7])
theorem q16tp : TabsP true q16R q16T q16t := mkTabsP (cutsGood q16Zok (by decide +kernel)) (by decide +kernel)
def q16PM : List Nat := [2,4,32]
def q16QM : List Nat := [1,8,16,64,128]
def q16C16 := toC16 q16t.cuts
def q16K16 := toC16 (q16t.kws.map mkKwM)
theorem q16cfg : DagCfg true q16R q16T q16E q16t 1 1 31 3 5 32 1057 32767 q16PM q16QM q16C16 q16K16 := mkDagCfg q16B q16tp (by decide +kernel)
def q16P : List (List Nat) := [[0]]
def q16W : Array Nat := #[w4,w0,w1]
def q16d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q16l3 : LevelN true q16T 3 q16d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q16cfg (LevelN_nil true q16T 2) rfl rfl (by decide +kernel)
theorem q16L : LowN true q16R q16T 4 := lowSearch q16B q16l3 (by decide +kernel)

def q17T : Nat := 2787207748804028078
def q17R : List Nat := [0,1,2,3]
def q17E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,3,11)]
theorem q17B : baseOK q17T q17R q17E = true := by decide +kernel
theorem q17s0 : SliceProp true q17R q17T (3855,4,[0,1,3],false) := mkSlice (w := 0) q17B q13B q13L (by decide +kernel)
theorem q17s1 : SliceProp true q17R q17T (65280,4,[0,1,2],false) := mkSlice (w := 8) q17B q16B q16L (by decide +kernel)
def q17Z : List SliceD := [(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem q17Zok : ∀ a ∈ q17Z, SliceProp true q17R q17T a := (sliceCons q17s0 (sliceCons q17s1 sliceEnd))
def q17C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q17t : Tabs := (q17C.map (mkCut true q17Z),[],[[]],[1,2,3,5,7,9,10,13],[0,4,6,8,11,12,14,15])
theorem q17tp : TabsP true q17R q17T q17t := mkTabsP (cutsGood q17Zok (by decide +kernel)) (by decide +kernel)
def q17PM : List Nat := [2,4,8,32,128,512,1024,8192]
def q17QM : List Nat := [1,16,64,256,2048,4096,16384,32768]
def q17C16 := toC16 q17t.cuts
def q17K16 := toC16 (q17t.kws.map mkKwM)
theorem q17cfg : DagCfg true q17R q17T q17E q17t 2 2 255 8 8 256 72340172838076673 18446744073709551615 q17PM q17QM q17C16 q17K16 := mkDagCfg q17B q17tp (by decide +kernel)
def q17P : List (List Nat) := [[0,1]]
def q17W : Array Nat := #[w4,w0,w1,w2]
def q17d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q17l4 : LevelN true q17T 4 q17d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,1,1] q17cfg (LevelN_nil true q17T 3) rfl rfl (by decide +kernel)
theorem q17L : LowN true q17R q17T 5 := lowSearch q17B q17l4 (by decide +kernel)

def q18T : Nat := 3973924358474577702
def q18R : List Nat := [0,1,2,3]
def q18E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,2,6),(3,8,0)]
theorem q18B : baseOK q18T q18R q18E = true := by decide +kernel
theorem q18s0 : SliceProp true q18R q18T (3855,4,[0,1,3],false) := mkSlice (w := 0) q18B q12B q12L (by decide +kernel)
theorem q18s1 : SliceProp true q18R q18T (255,4,[0,1,2],false) := mkSlice (w := 0) q18B q16B q16L (by decide +kernel)
def q18Z : List SliceD := [(3855,4,[0,1,3],false),(255,4,[0,1,2],false)]
theorem q18Zok : ∀ a ∈ q18Z, SliceProp true q18R q18T a := (sliceCons q18s0 (sliceCons q18s1 sliceEnd))
def q18C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q18t : Tabs := (q18C.map (mkCut true q18Z),[],[[]],[1,2,5,8,9,10,12,13],[0,3,4,6,7,11,14,15])
theorem q18tp : TabsP true q18R q18T q18t := mkTabsP (cutsGood q18Zok (by decide +kernel)) (by decide +kernel)
def q18PM : List Nat := [2,4,32,256,512,1024,4096,8192]
def q18QM : List Nat := [1,8,16,64,128,2048,16384,32768]
def q18C16 := toC16 q18t.cuts
def q18K16 := toC16 (q18t.kws.map mkKwM)
theorem q18cfg : DagCfg true q18R q18T q18E q18t 2 2 255 8 8 256 72340172838076673 18446744073709551615 q18PM q18QM q18C16 q18K16 := mkDagCfg q18B q18tp (by decide +kernel)
def q18P : List (List Nat) := [[0,1]]
def q18W : Array Nat := #[w4,w0,w1,w2]
def q18d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q18l4 : LevelN true q18T 4 q18d4 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,0,0,1,1] q18cfg (LevelN_nil true q18T 3) rfl rfl (by decide +kernel)
theorem q18L : LowN true q18R q18T 5 := lowSearch q18B q18l4 (by decide +kernel)

def q19T : Nat := 14429753386658220096
def q19R : List Nat := [0,1,2,3]
def q19E : List (Nat × Nat × Nat) := [(0,6,7),(1,6,4),(2,6,2),(3,11,3)]
theorem q19B : baseOK q19T q19R q19E = true := by decide +kernel
def q19Z : List SliceD := []
theorem q19Zok : ∀ a ∈ q19Z, SliceProp true q19R q19T a := sliceEnd
def q19C : List (Nat × List (Nat × Nat × Nat)) := []
def q19t : Tabs := (q19C.map (mkCut true q19Z),[],[[]],[6,11,14,15],[0,1,2,3,4,5,7,8,9,10,12,13])
theorem q19tp : TabsP true q19R q19T q19t := mkTabsP (cutsGood q19Zok (by decide +kernel)) (by decide +kernel)
def q19PM : List Nat := [64,2048,16384,32768]
def q19QM : List Nat := [1,2,4,8,16,32,128,256,512,1024,4096,8192]
def q19C16 := toC16 q19t.cuts
def q19K16 := toC16 (q19t.kws.map mkKwM)
theorem q19cfg : DagCfg true q19R q19T q19E q19t 0 0 4095 4 12 4096 68736258049 281474976710655 q19PM q19QM q19C16 q19K16 := mkDagCfg q19B q19tp (by decide +kernel)
def q19P : List (List Nat) := []
def q19W : Array Nat := #[w4,w0,w1,w2]
def q19d3 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q19l3 : LevelN true q19T 3 q19d3 := levelStep_fast (nl := 0) (nx := []) [] q19cfg (LevelN_nil true q19T 2) rfl rfl (by decide +kernel)
theorem q19L : LowN true q19R q19T 4 := lowSearch q19B q19l3 (by decide +kernel)

def q20T : Nat := 4016971922339210926
def q20R : List Nat := [0,1,2,3,4]
def q20E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,3,11),(4,16,0)]
theorem q20B : baseOK q20T q20R q20E = true := by decide +kernel
theorem q20s0 : SliceProp true q20R q20T (5570645,3,[1,2,4],false) := mkSlice (w := 0) q20B q0B q0L (by decide +kernel)
theorem q20s1 : SliceProp true q20R q20T (52428,3,[0,2,3],true) := mkSlice (w := 2) q20B q11B q11L (by decide +kernel)
theorem q20s2 : SliceProp true q20R q20T (3435921408,3,[0,2,3],true) := mkSlice (w := 18) q20B q11B q11L (by decide +kernel)
theorem q20s3 : SliceProp true q20R q20T (251662080,4,[0,1,4],false) := mkSlice (w := 8) q20B q12B q12L (by decide +kernel)
theorem q20s4 : SliceProp true q20R q20T (3855,4,[0,1,3],false) := mkSlice (w := 0) q20B q13B q13L (by decide +kernel)
theorem q20s5 : SliceProp true q20R q20T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q20B q14B q14L (by decide +kernel)
theorem q20s6 : SliceProp true q20R q20T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) q20B q15B q15L (by decide +kernel)
theorem q20s7 : SliceProp true q20R q20T (65280,4,[0,1,2],false) := mkSlice (w := 8) q20B q16B q16L (by decide +kernel)
theorem q20s8 : SliceProp true q20R q20T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) q20B q18B q18L (by decide +kernel)
theorem q20s9 : SliceProp true q20R q20T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q20B q17B q17L (by decide +kernel)
theorem q20s10 : SliceProp true q20R q20T (4294901760,4,[0,1,2,3],true) := mkSlice (w := 16) q20B q19B q19L (by decide +kernel)
def q20Z : List SliceD := [(5570645,3,[1,2,4],false),(52428,3,[0,2,3],true),(3435921408,3,[0,2,3],true),(251662080,4,[0,1,4],false),(3855,4,[0,1,3],false),(252645135,5,[0,1,3,4],false),(4042322160,4,[0,1,3,4],false),(65280,4,[0,1,2],false),(4278255360,5,[0,1,2,4],false),(65535,5,[0,1,2,3],false),(4294901760,4,[0,1,2,3],true)]
theorem q20Zok : ∀ a ∈ q20Z, SliceProp true q20R q20T a := (sliceCons q20s0 (sliceCons q20s1 (sliceCons q20s2 (sliceCons q20s3 (sliceCons q20s4 (sliceCons q20s5 (sliceCons q20s6 (sliceCons q20s7 (sliceCons q20s8 (sliceCons q20s9 (sliceCons q20s10 sliceEnd)))))))))))
def q20C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(5,[]),(8,[]),(9,[]),(6,[]),(10,[]),(2,[]),(3,[]),(4,[]),(7,[])]
def q20t : Tabs := (q20C.map (mkCut true q20Z),[],[[]],[1,2,3,5,7,9,10,13,16,17,18,19,20,21,23,24,25,26,28,29],[0,4,6,8,11,12,14,15,22,27,30,31])
theorem q20tp : TabsP true q20R q20T q20t := mkTabsP (cutsGood q20Zok (by decide +kernel)) (by decide +kernel)
def q20PM : List Nat := [2,4,8,32,128,512,1024,8192,65536,131072,262144,524288,1048576,2097152,8388608,16777216,33554432,67108864,268435456,536870912]
def q20QM : List Nat := [1,16,64,256,2048,4096,16384,32768,4194304,134217728,1073741824,2147483648]
def q20C16 := toC16 q20t.cuts
def q20K16 := toC16 (q20t.kws.map mkKwM)
theorem q20cfg : DagCfg true q20R q20T q20E q20t 11 11 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) q20PM q20QM q20C16 q20K16 := mkDagCfg q20B q20tp (by decide +kernel)
def q20P : List (List Nat) := [[0,2,3,4,10,8,9,1,6,12,5,11,7,13,14,15],[16,17]]
def q20W : Array Nat := #[w4,w0,w2,w5,w1,w145,w291,w63,w26,w105,12587190073825341102,w7,18446650250148948650,w23,w292,6148895926524396612,6196747256691901644]
def q20d3 : List (List Nat) := maskRows q20W [0,1,9] [493,17170,2491]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l3 : LevelN true q20T 3 q20d3 := levelStep_fast (nl := 0) (nx := []) [] q20cfg (LevelN_nil true q20T 2) rfl rfl (by decide +kernel)
def q20x3 := toC16 q20d3
theorem q20n3 : 3 = q20d3.length := rfl
def q20d4 : List (List Nat) := maskRows q20W [0,1,2,3,4] [335,4839,507,5387,3699,367,535]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l4 : LevelN true q20T 4 q20d4 := levelStep_fast (nl := 3) (nx := q20x3) [11,11,12,13,12] q20cfg q20l3 q20n3 rfl (by decide +kernel)
def q20x4 := toC16 q20d4
theorem q20n4 : 7 = q20d4.length := rfl
def q20h5 : Array Nat := #[16407,43,5181,4174,4687]
def q20d5 : List (List Nat) := maskRows q20W [0,1,4,2,3] [415,283,215,431,315,471,239]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l5 : LevelN true q20T 5 q20d5 := levelStep_fast (nl := 7) (nx := q20x4) (hExpand q20h5 4 5 16 32 [0x10850e1841e082aa2c5b8cf17830e36ea,0x6eae38fd0f7d8413c7b0c08d90142085f,0x4ee1fc1e07eaaeb061db810719e7e191,0x7c10708278c36]) q20cfg q20l4 q20n4 rfl (by decide +kernel)
def q20x5 := toC16 q20d5
theorem q20n5 : 7 = q20d5.length := rfl
def q20h6 : Array Nat := #[1041,787,28,8221,535]
def q20d6 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q20l6 : LevelN true q20T 6 q20d6 := levelStep_fast (nl := 7) (nx := q20x5) (hExpand q20h6 3 5 8 32 [0x328655ceb3f95b22c2b80ffafdb0,0x5542c40ffff55]) q20cfg q20l5 q20n5 rfl (by decide +kernel)
theorem q20L : LowN true q20R q20T 7 := lowSearch q20B q20l6 (by decide +kernel)

def q21T : Nat := 3327647950551526958
def q21R : List Nat := [0,1,2]
def q21E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6)]
theorem q21B : baseOK q21T q21R q21E = true := by decide +kernel
def q21Z : List SliceD := []
theorem q21Zok : ∀ a ∈ q21Z, SliceProp true q21R q21T a := sliceEnd
def q21C : List (Nat × List (Nat × Nat × Nat)) := []
def q21t : Tabs := (q21C.map (mkCut true q21Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem q21tp : TabsP true q21R q21T q21t := mkTabsP (cutsGood q21Zok (by decide +kernel)) (by decide +kernel)
def q21PM : List Nat := [2,4,8,32]
def q21QM : List Nat := [1,16,64,128]
def q21C16 := toC16 q21t.cuts
def q21K16 := toC16 (q21t.kws.map mkKwM)
theorem q21cfg : DagCfg true q21R q21T q21E q21t 0 0 15 4 4 16 4369 65535 q21PM q21QM q21C16 q21K16 := mkDagCfg q21B q21tp (by decide +kernel)
def q21P : List (List Nat) := []
def q21W : Array Nat := #[w4,w0,w1]
def q21d2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q21l2 : LevelN true q21T 2 q21d2 := levelStep_fast (nl := 0) (nx := []) [] q21cfg (LevelN_nil true q21T 1) rfl rfl (by decide +kernel)
theorem q21L : LowN true q21R q21T 3 := lowSearch q21B q21l2 (by decide +kernel)

def q22T : Nat := 9164402129424514862
def q22R : List Nat := [0,1,2,3]
def q22E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,2,6),(3,8,0)]
theorem q22B : baseOK q22T q22R q22E = true := by decide +kernel
theorem q22s0 : SliceProp true q22R q22T (61680,3,[0,1,3],false) := mkSlice (w := 4) q22B q0B q0L (by decide +kernel)
theorem q22s1 : SliceProp true q22R q22T (255,3,[0,1,2],false) := mkSlice (w := 0) q22B q21B q21L (by decide +kernel)
def q22Z : List SliceD := [(61680,3,[0,1,3],false),(255,3,[0,1,2],false)]
theorem q22Zok : ∀ a ∈ q22Z, SliceProp true q22R q22T a := (sliceCons q22s0 (sliceCons q22s1 sliceEnd))
def q22C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def q22t : Tabs := (q22C.map (mkCut true q22Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,14],[0,4,6,7,15])
theorem q22tp : TabsP true q22R q22T q22t := mkTabsP (cutsGood q22Zok (by decide +kernel)) (by decide +kernel)
def q22PM : List Nat := [2,4,8,32,256,512,1024,2048,4096,8192,16384]
def q22QM : List Nat := [1,16,64,128,32768]
def q22C16 := toC16 q22t.cuts
def q22K16 := toC16 (q22t.kws.map mkKwM)
theorem q22cfg : DagCfg true q22R q22T q22E q22t 2 2 31 11 5 32 1162219258676257 36028797018963967 q22PM q22QM q22C16 q22K16 := mkDagCfg q22B q22tp (by decide +kernel)
def q22P : List (List Nat) := [[2,0,3,1]]
def q22W : Array Nat := #[w4,w0,w1,w2,w16,w12]
def q22d3 : List (List Nat) := maskRows q22W [0,1,2] [47,371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l3 : LevelN true q22T 3 q22d3 := levelStep_fast (nl := 0) (nx := []) [] q22cfg (LevelN_nil true q22T 2) rfl rfl (by decide +kernel)
def q22x3 := toC16 q22d3
theorem q22n3 : 2 = q22d3.length := rfl
def q22d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q22l4 : LevelN true q22T 4 q22d4 := levelStep_fast (nl := 2) (nx := q22x3) [2,0,3,1] q22cfg q22l3 q22n3 rfl (by decide +kernel)
theorem q22L : LowN true q22R q22T 5 := lowSearch q22B q22l4 (by decide +kernel)

def q23T : Nat := 8607073171372406642
def q23R : List Nat := [0,1,2,3]
def q23E : List (Nat × Nat × Nat) := [(0,1,0),(1,1,3),(2,4,0),(3,8,0)]
theorem q23B : baseOK q23T q23R q23E = true := by decide +kernel
theorem q23s0 : SliceProp true q23R q23T (3855,3,[0,1,3],false) := mkSlice (w := 0) q23B q0B q0L (by decide +kernel)
def q23Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem q23Zok : ∀ a ∈ q23Z, SliceProp true q23R q23T a := (sliceCons q23s0 sliceEnd)
def q23C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q23t : Tabs := (q23C.map (mkCut true q23Z),[],[[]],[1,4,5,6,8,9,10,12,13,14],[0,2,3,7,11,15])
theorem q23tp : TabsP true q23R q23T q23t := mkTabsP (cutsGood q23Zok (by decide +kernel)) (by decide +kernel)
def q23PM : List Nat := [2,16,32,64,256,512,1024,4096,8192,16384]
def q23QM : List Nat := [1,4,8,128,2048,32768]
def q23C16 := toC16 q23t.cuts
def q23K16 := toC16 (q23t.kws.map mkKwM)
theorem q23cfg : DagCfg true q23R q23T q23E q23t 1 1 63 10 6 64 18300341342965825 1152921504606846975 q23PM q23QM q23C16 q23K16 := mkDagCfg q23B q23tp (by decide +kernel)
def q23P : List (List Nat) := [[0]]
def q23W : Array Nat := #[w4,w0,w1,w2]
def q23d3 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q23l3 : LevelN true q23T 3 q23d3 := levelStep_fast (nl := 0) (nx := []) [0] q23cfg (LevelN_nil true q23T 2) rfl rfl (by decide +kernel)
theorem q23L : LowN true q23R q23T 4 := lowSearch q23B q23l3 (by decide +kernel)

def q24T : Nat := 8286186801584829182
def q24R : List Nat := [0,1,2,3]
def q24E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,2,10)]
theorem q24B : baseOK q24T q24R q24E = true := by decide +kernel
theorem q24s0 : SliceProp true q24R q24T (3855,3,[0,1,3],false) := mkSlice (w := 0) q24B q21B q21L (by decide +kernel)
theorem q24s1 : SliceProp true q24R q24T (65280,3,[0,1,2],false) := mkSlice (w := 8) q24B q0B q0L (by decide +kernel)
def q24Z : List SliceD := [(3855,3,[0,1,3],false),(65280,3,[0,1,2],false)]
theorem q24Zok : ∀ a ∈ q24Z, SliceProp true q24R q24T a := (sliceCons q24s0 (sliceCons q24s1 sliceEnd))
def q24C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q24t : Tabs := (q24C.map (mkCut true q24Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,14],[0,8,10,11,15])
theorem q24tp : TabsP true q24R q24T q24t := mkTabsP (cutsGood q24Zok (by decide +kernel)) (by decide +kernel)
def q24PM : List Nat := [2,4,8,16,32,64,128,512,4096,8192,16384]
def q24QM : List Nat := [1,256,1024,2048,32768]
def q24C16 := toC16 q24t.cuts
def q24K16 := toC16 (q24t.kws.map mkKwM)
theorem q24cfg : DagCfg true q24R q24T q24E q24t 2 2 31 11 5 32 1162219258676257 36028797018963967 q24PM q24QM q24C16 q24K16 := mkDagCfg q24B q24tp (by decide +kernel)
def q24P : List (List Nat) := [[2,0,3,1]]
def q24W : Array Nat := #[w4,w0,w1,w2,w63,w23]
def q24d3 : List (List Nat) := maskRows q24W [0,1,4] [39,363]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l3 : LevelN true q24T 3 q24d3 := levelStep_fast (nl := 0) (nx := []) [] q24cfg (LevelN_nil true q24T 2) rfl rfl (by decide +kernel)
def q24x3 := toC16 q24d3
theorem q24n3 : 2 = q24d3.length := rfl
def q24d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q24l4 : LevelN true q24T 4 q24d4 := levelStep_fast (nl := 2) (nx := q24x3) [2,0,3,1] q24cfg q24l3 q24n3 rfl (by decide +kernel)
theorem q24L : LowN true q24R q24T 5 := lowSearch q24B q24l4 (by decide +kernel)

def q25T : Nat := 8646756246835131134
def q25R : List Nat := [0,1,2,3,4]
def q25E : List (Nat × Nat × Nat) := [(0,1,0),(1,2,0),(2,4,0),(3,2,10),(4,16,0)]
theorem q25B : baseOK q25T q25R q25E = true := by decide +kernel
theorem q25s0 : SliceProp true q25R q25T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) q25B q22B q22L (by decide +kernel)
theorem q25s1 : SliceProp true q25R q25T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) q25B q23B q23L (by decide +kernel)
theorem q25s2 : SliceProp true q25R q25T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q25B q24B q24L (by decide +kernel)
def q25Z : List SliceD := [(252645135,5,[0,1,3,4],false),(4278255360,4,[0,1,2,4],false),(65535,5,[0,1,2,3],false)]
theorem q25Zok : ∀ a ∈ q25Z, SliceProp true q25R q25T a := (sliceCons q25s0 (sliceCons q25s1 (sliceCons q25s2 sliceEnd)))
def q25C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(0,1,2)]),(1,[])]
def q25t : Tabs := (q25C.map (mkCut true q25Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,14,16,17,18,19,20,21,22,23,24,25,26,28,29,30],[0,8,10,11,15,27,31])
theorem q25tp : TabsP true q25R q25T q25t := mkTabsP (cutsGood q25Zok (by decide +kernel)) (by decide +kernel)
def q25PM : List Nat := [2,4,8,16,32,64,128,512,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824]
def q25QM : List Nat := [1,256,1024,2048,32768,134217728,2147483648]
def q25C16 := toC16 q25t.cuts
def q25K16 := toC16 (q25t.kws.map mkKwM)
theorem q25cfg : DagCfg true q25R q25T q25E q25t 4 4 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) q25PM q25QM q25C16 q25K16 := mkDagCfg q25B q25tp (by decide +kernel)
def q25P : List (List Nat) := [[0,1,2,3]]
def q25W : Array Nat := #[w4,w0,w1,w2,w5]
def q25d5 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q25l5 : LevelN true q25T 5 q25d5 := levelStep_fast (nl := 0) (nx := []) [0,0,1,1,2,3,0,0,0,0,0] q25cfg (LevelN_nil true q25T 4) rfl rfl (by decide +kernel)
theorem q25L : LowN true q25R q25T 6 := lowSearch q25B q25l5 (by decide +kernel)

def q26T : Nat := 13310591802206107832
def q26R : List Nat := [0,1,2]
def q26E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0)]
theorem q26B : baseOK q26T q26R q26E = true := by decide +kernel
def q26Z : List SliceD := []
theorem q26Zok : ∀ a ∈ q26Z, SliceProp true q26R q26T a := sliceEnd
def q26C : List (Nat × List (Nat × Nat × Nat)) := []
def q26t : Tabs := (q26C.map (mkCut true q26Z),[],[[]],[3,4,5,7],[0,1,2,6])
theorem q26tp : TabsP true q26R q26T q26t := mkTabsP (cutsGood q26Zok (by decide +kernel)) (by decide +kernel)
def q26PM : List Nat := [8,16,32,128]
def q26QM : List Nat := [1,2,4,64]
def q26C16 := toC16 q26t.cuts
def q26K16 := toC16 (q26t.kws.map mkKwM)
theorem q26cfg : DagCfg true q26R q26T q26E q26t 0 0 15 4 4 16 4369 65535 q26PM q26QM q26C16 q26K16 := mkDagCfg q26B q26tp (by decide +kernel)
def q26P : List (List Nat) := []
def q26W : Array Nat := #[w4,w0,w1]
def q26d2 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q26l2 : LevelN true q26T 2 q26d2 := levelStep_fast (nl := 0) (nx := []) [] q26cfg (LevelN_nil true q26T 1) rfl rfl (by decide +kernel)
theorem q26L : LowN true q26R q26T 3 := lowSearch q26B q26l2 (by decide +kernel)

def q27T : Nat := 13599952493558414524
def q27R : List Nat := [0,1,2]
def q27E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6)]
theorem q27B : baseOK q27T q27R q27E = true := by decide +kernel
theorem q27s0 : SliceProp true q27R q27T (85,3,[1,2],false) := mkSlice (w := 0) q27B q1B q1L (by decide +kernel)
def q27Z : List SliceD := [(85,3,[1,2],false)]
theorem q27Zok : ∀ a ∈ q27Z, SliceProp true q27R q27T a := (sliceCons q27s0 sliceEnd)
def q27C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q27t : Tabs := (q27C.map (mkCut true q27Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem q27tp : TabsP true q27R q27T q27t := mkTabsP (cutsGood q27Zok (by decide +kernel)) (by decide +kernel)
def q27PM : List Nat := [4,8,16,32,128]
def q27QM : List Nat := [1,2,64]
def q27C16 := toC16 q27t.cuts
def q27K16 := toC16 (q27t.kws.map mkKwM)
theorem q27cfg : DagCfg true q27R q27T q27E q27t 1 1 7 5 3 8 4681 32767 q27PM q27QM q27C16 q27K16 := mkDagCfg q27B q27tp (by decide +kernel)
def q27P : List (List Nat) := [[0]]
def q27W : Array Nat := #[w4,w0,w1]
def q27d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q27l3 : LevelN true q27T 3 q27d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q27cfg (LevelN_nil true q27T 2) rfl rfl (by decide +kernel)
theorem q27L : LowN true q27R q27T 4 := lowSearch q27B q27l3 (by decide +kernel)

def q28T : Nat := 13311717719293081788
def q28R : List Nat := [0,1,2,3]
def q28E : List (Nat × Nat × Nat) := [(0,7,6),(1,2,0),(2,2,6),(3,2,10)]
theorem q28B : baseOK q28T q28R q28E = true := by decide +kernel
theorem q28s0 : SliceProp true q28R q28T (21845,4,[1,2,3],false) := mkSlice (w := 0) q28B q2B q2L (by decide +kernel)
theorem q28s1 : SliceProp true q28R q28T (255,4,[0,1,2],false) := mkSlice (w := 0) q28B q27B q27L (by decide +kernel)
def q28Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false)]
theorem q28Zok : ∀ a ∈ q28Z, SliceProp true q28R q28T a := (sliceCons q28s0 (sliceCons q28s1 sliceEnd))
def q28C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q28t : Tabs := (q28C.map (mkCut true q28Z),[],[[]],[2,3,4,5,7,11,12,13,15],[0,1,6,8,9,10,14])
theorem q28tp : TabsP true q28R q28T q28t := mkTabsP (cutsGood q28Zok (by decide +kernel)) (by decide +kernel)
def q28PM : List Nat := [4,8,16,32,128,2048,4096,8192,32768]
def q28QM : List Nat := [1,2,64,256,512,1024,16384]
def q28C16 := toC16 q28t.cuts
def q28K16 := toC16 (q28t.kws.map mkKwM)
theorem q28cfg : DagCfg true q28R q28T q28E q28t 2 2 127 9 7 128 72624976668147841 9223372036854775807 q28PM q28QM q28C16 q28K16 := mkDagCfg q28B q28tp (by decide +kernel)
def q28P : List (List Nat) := [[0,1]]
def q28W : Array Nat := #[w4,w0,w1,w2]
def q28d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q28l4 : LevelN true q28T 4 q28d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,1,1,1,1] q28cfg (LevelN_nil true q28T 3) rfl rfl (by decide +kernel)
theorem q28L : LowN true q28R q28T 5 := lowSearch q28B q28l4 (by decide +kernel)

def q29T : Nat := 4051049678932293688
def q29R : List Nat := [0,1,2]
def q29E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7)]
theorem q29B : baseOK q29T q29R q29E = true := by decide +kernel
theorem q29s0 : SliceProp true q29R q29T (170,3,[1,2],false) := mkSlice (w := 1) q29B q1B q1L (by decide +kernel)
def q29Z : List SliceD := [(170,3,[1,2],false)]
theorem q29Zok : ∀ a ∈ q29Z, SliceProp true q29R q29T a := (sliceCons q29s0 sliceEnd)
def q29C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q29t : Tabs := (q29C.map (mkCut true q29Z),[],[[]],[3,4,5],[0,1,2,6,7])
theorem q29tp : TabsP true q29R q29T q29t := mkTabsP (cutsGood q29Zok (by decide +kernel)) (by decide +kernel)
def q29PM : List Nat := [8,16,32]
def q29QM : List Nat := [1,2,4,64,128]
def q29C16 := toC16 q29t.cuts
def q29K16 := toC16 (q29t.kws.map mkKwM)
theorem q29cfg : DagCfg true q29R q29T q29E q29t 1 1 31 3 5 32 1057 32767 q29PM q29QM q29C16 q29K16 := mkDagCfg q29B q29tp (by decide +kernel)
def q29P : List (List Nat) := [[0]]
def q29W : Array Nat := #[w4,w0,w1]
def q29d3 : List (List Nat) := [[w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q29l3 : LevelN true q29T 3 q29d3 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0] q29cfg (LevelN_nil true q29T 2) rfl rfl (by decide +kernel)
theorem q29L : LowN true q29R q29T 4 := lowSearch q29B q29l3 (by decide +kernel)

def q30T : Nat := 9167216922141949752
def q30R : List Nat := [0,1,2,3]
def q30E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7),(3,8,0)]
theorem q30B : baseOK q30T q30R q30E = true := by decide +kernel
theorem q30s0 : SliceProp true q30R q30T (170,3,[1,2],false) := mkSlice (w := 1) q30B q1B q1L (by decide +kernel)
theorem q30s1 : SliceProp true q30R q30T (43690,4,[1,2,3],false) := mkSlice (w := 1) q30B q12B q12L (by decide +kernel)
theorem q30s2 : SliceProp true q30R q30T (52428,3,[0,2,3],false) := mkSlice (w := 2) q30B q0B q0L (by decide +kernel)
theorem q30s3 : SliceProp true q30R q30T (255,4,[0,1,2],false) := mkSlice (w := 0) q30B q29B q29L (by decide +kernel)
def q30Z : List SliceD := [(170,3,[1,2],false),(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(255,4,[0,1,2],false)]
theorem q30Zok : ∀ a ∈ q30Z, SliceProp true q30R q30T a := (sliceCons q30s0 (sliceCons q30s1 (sliceCons q30s2 (sliceCons q30s3 sliceEnd))))
def q30C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def q30t : Tabs := (q30C.map (mkCut true q30Z),[],[[]],[3,4,5,8,9,10,11,12,13,14],[0,1,2,6,7,15])
theorem q30tp : TabsP true q30R q30T q30t := mkTabsP (cutsGood q30Zok (by decide +kernel)) (by decide +kernel)
def q30PM : List Nat := [8,16,32,256,512,1024,2048,4096,8192,16384]
def q30QM : List Nat := [1,2,4,64,128,32768]
def q30C16 := toC16 q30t.cuts
def q30K16 := toC16 (q30t.kws.map mkKwM)
theorem q30cfg : DagCfg true q30R q30T q30E q30t 4 4 63 10 6 64 18300341342965825 1152921504606846975 q30PM q30QM q30C16 q30K16 := mkDagCfg q30B q30tp (by decide +kernel)
def q30P : List (List Nat) := [[0,2,5,1,3,4,6]]
def q30W : Array Nat := #[w1,w0,w2,w4,w11,w12,w26,w14]
def q30d3 : List (List Nat) := maskRows q30W [4,0,1] [71,459]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l3 : LevelN true q30T 3 q30d3 := levelStep_fast (nl := 0) (nx := []) [] q30cfg (LevelN_nil true q30T 2) rfl rfl (by decide +kernel)
def q30x3 := toC16 q30d3
theorem q30n3 : 2 = q30d3.length := rfl
def q30d4 : List (List Nat) := maskRows q30W [1,0,2] [47,343,543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l4 : LevelN true q30T 4 q30d4 := levelStep_fast (nl := 2) (nx := q30x3) [0,0,4,3,5,1,3,3,5] q30cfg q30l3 q30n3 rfl (by decide +kernel)
def q30x4 := toC16 q30d4
theorem q30n4 : 3 = q30d4.length := rfl
def q30d5 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q30l5 : LevelN true q30T 5 q30d5 := levelStep_fast (nl := 3) (nx := q30x4) (decHints q30P 10 [103437361078352]) q30cfg q30l4 q30n4 rfl (by decide +kernel)
theorem q30L : LowN true q30R q30T 6 := lowSearch q30B q30l5 (by decide +kernel)

def q31T : Nat := 4105093699107043576
def q31R : List Nat := [0,1,2,3]
def q31E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,6,14)]
theorem q31B : baseOK q31T q31R q31E = true := by decide +kernel
theorem q31s0 : SliceProp true q31R q31T (43690,4,[1,2,3],false) := mkSlice (w := 1) q31B q13B q13L (by decide +kernel)
theorem q31s1 : SliceProp true q31R q31T (65280,4,[0,1,2],false) := mkSlice (w := 8) q31B q29B q29L (by decide +kernel)
def q31Z : List SliceD := [(43690,4,[1,2,3],false),(65280,4,[0,1,2],false)]
theorem q31Zok : ∀ a ∈ q31Z, SliceProp true q31R q31T a := (sliceCons q31s0 (sliceCons q31s1 sliceEnd))
def q31C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q31t : Tabs := (q31C.map (mkCut true q31Z),[],[[]],[3,4,5,6,7,11,12,13],[0,1,2,8,9,10,14,15])
theorem q31tp : TabsP true q31R q31T q31t := mkTabsP (cutsGood q31Zok (by decide +kernel)) (by decide +kernel)
def q31PM : List Nat := [8,16,32,64,128,2048,4096,8192]
def q31QM : List Nat := [1,2,4,256,512,1024,16384,32768]
def q31C16 := toC16 q31t.cuts
def q31K16 := toC16 (q31t.kws.map mkKwM)
theorem q31cfg : DagCfg true q31R q31T q31E q31t 2 2 255 8 8 256 72340172838076673 18446744073709551615 q31PM q31QM q31C16 q31K16 := mkDagCfg q31B q31tp (by decide +kernel)
def q31P : List (List Nat) := [[0,1]]
def q31W : Array Nat := #[w4,w0,w1,w2]
def q31d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q31l4 : LevelN true q31T 4 q31d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,1,1,1,1] q31cfg (LevelN_nil true q31T 3) rfl rfl (by decide +kernel)
theorem q31L : LowN true q31R q31T 5 := lowSearch q31B q31l4 (by decide +kernel)

def q32T : Nat := 9223153201828542712
def q32R : List Nat := [0,1,2,3,4]
def q32E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,6,14),(4,16,0)]
theorem q32B : baseOK q32T q32R q32E = true := by decide +kernel
theorem q32s0 : SliceProp true q32R q32T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q32B q14B q14L (by decide +kernel)
theorem q32s1 : SliceProp true q32R q32T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) q32B q22B q22L (by decide +kernel)
theorem q32s2 : SliceProp true q32R q32T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) q32B q30B q30L (by decide +kernel)
theorem q32s3 : SliceProp true q32R q32T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) q32B q31B q31L (by decide +kernel)
def q32Z : List SliceD := [(2863311530,5,[1,2,3,4],false),(3435973836,5,[0,2,3,4],false),(4278255360,6,[0,1,2,4],false),(65535,5,[0,1,2,3],false)]
theorem q32Zok : ∀ a ∈ q32Z, SliceProp true q32R q32T a := (sliceCons q32s0 (sliceCons q32s1 (sliceCons q32s2 (sliceCons q32s3 sliceEnd))))
def q32C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def q32t : Tabs := (q32C.map (mkCut true q32Z),[],[[]],[3,4,5,6,7,11,12,13,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],[0,1,2,8,9,10,14,15,31])
theorem q32tp : TabsP true q32R q32T q32t := mkTabsP (cutsGood q32Zok (by decide +kernel)) (by decide +kernel)
def q32PM : List Nat := [8,16,32,64,128,2048,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def q32QM : List Nat := [1,2,4,256,512,1024,16384,32768,2147483648]
def q32C16 := toC16 q32t.cuts
def q32K16 := toC16 (q32t.kws.map mkKwM)
theorem q32cfg : DagCfg true q32R q32T q32E q32t 4 4 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) q32PM q32QM q32C16 q32K16 := mkDagCfg q32B q32tp (by decide +kernel)
def q32P : List (List Nat) := [[0,1,2,3]]
def q32W : Array Nat := #[w4,w0,w1,w2,w5]
def q32h6 : Array Nat := #[11,796,541,279]
def q32d6 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q32l6 : LevelN true q32T 6 q32d6 := levelStep_fast (nl := 0) (nx := []) (decHints q32P 12 [16293517550818287632,1]) q32cfg (LevelN_nil true q32T 5) rfl rfl (by decide +kernel)
theorem q32L : LowN true q32R q32T 7 := lowSearch q32B q32l6 (by decide +kernel)

def q33T : Nat := 5714029216392826700
def q33R : List Nat := [0,1,2,3]
def q33E : List (Nat × Nat × Nat) := [(0,6,7),(1,2,0),(2,3,7),(3,8,0)]
theorem q33B : baseOK q33T q33R q33E = true := by decide +kernel
def q33Z : List SliceD := []
theorem q33Zok : ∀ a ∈ q33Z, SliceProp true q33R q33T a := sliceEnd
def q33C : List (Nat × List (Nat × Nat × Nat)) := []
def q33t : Tabs := (q33C.map (mkCut true q33Z),[],[[]],[2,3,6,8,9,10,11,14],[0,1,4,5,7,12,13,15])
theorem q33tp : TabsP true q33R q33T q33t := mkTabsP (cutsGood q33Zok (by decide +kernel)) (by decide +kernel)
def q33PM : List Nat := [4,8,64,256,512,1024,2048,16384]
def q33QM : List Nat := [1,2,16,32,128,4096,8192,32768]
def q33C16 := toC16 q33t.cuts
def q33K16 := toC16 (q33t.kws.map mkKwM)
theorem q33cfg : DagCfg true q33R q33T q33E q33t 0 0 255 8 8 256 72340172838076673 18446744073709551615 q33PM q33QM q33C16 q33K16 := mkDagCfg q33B q33tp (by decide +kernel)
def q33P : List (List Nat) := []
def q33W : Array Nat := #[w4,w0,w1,w2]
def q33d3 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q33l3 : LevelN true q33T 3 q33d3 := levelStep_fast (nl := 0) (nx := []) [] q33cfg (LevelN_nil true q33T 2) rfl rfl (by decide +kernel)
theorem q33L : LowN true q33R q33T 4 := lowSearch q33B q33l3 (by decide +kernel)

def q34T : Nat := 5750899689571437772
def q34R : List Nat := [0,1,2,3,4]
def q34E : List (Nat × Nat × Nat) := [(0,14,15),(1,2,0),(2,11,15),(3,7,15),(4,16,0)]
theorem q34B : baseOK q34T q34R q34E = true := by decide +kernel
theorem q34s0 : SliceProp true q34R q34T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) q34B q15B q15L (by decide +kernel)
def q34Z : List SliceD := [(2863311530,4,[1,2,3,4],false)]
theorem q34Zok : ∀ a ∈ q34Z, SliceProp true q34R q34T a := (sliceCons q34s0 sliceEnd)
def q34C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def q34t : Tabs := (q34C.map (mkCut true q34Z),[],[[]],[2,3,6,7,10,11,14,16,17,18,19,22,23,24,25,26,27,30],[0,1,4,5,8,9,12,13,15,20,21,28,29,31])
theorem q34tp : TabsP true q34R q34T q34t := mkTabsP (cutsGood q34Zok (by decide +kernel)) (by decide +kernel)
def q34PM : List Nat := [4,8,64,128,1024,2048,16384,65536,131072,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728,1073741824]
def q34QM : List Nat := [1,2,16,32,256,512,4096,8192,32768,1048576,2097152,268435456,536870912,2147483648]
def q34C16 := toC16 q34t.cuts
def q34K16 := toC16 (q34t.kws.map mkKwM)
theorem q34cfg : DagCfg true q34R q34T q34E q34t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) q34PM q34QM q34C16 q34K16 := mkDagCfg q34B q34tp (by decide +kernel)
def q34P : List (List Nat) := [[0]]
def q34W : Array Nat := #[w4,w0,w1,w2,w5]
def q34d4 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q34l4 : LevelN true q34T 4 q34d4 := levelStep_fast (nl := 0) (nx := []) [0] q34cfg (LevelN_nil true q34T 3) rfl rfl (by decide +kernel)
theorem q34L : LowN true q34R q34T 5 := lowSearch q34B q34l4 (by decide +kernel)

def q35T : Nat := 14769780346924354808
def q35R : List Nat := [0,1,2,3]
def q35E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,4,12)]
theorem q35B : baseOK q35T q35R q35E = true := by decide +kernel
def q35Z : List SliceD := []
theorem q35Zok : ∀ a ∈ q35Z, SliceProp true q35R q35T a := sliceEnd
def q35C : List (Nat × List (Nat × Nat × Nat)) := []
def q35t : Tabs := (q35C.map (mkCut true q35Z),[],[[]],[3,4,5,6,7,10,11,14,15],[0,1,2,8,9,12,13])
theorem q35tp : TabsP true q35R q35T q35t := mkTabsP (cutsGood q35Zok (by decide +kernel)) (by decide +kernel)
def q35PM : List Nat := [8,16,32,64,128,1024,2048,16384,32768]
def q35QM : List Nat := [1,2,4,256,512,4096,8192]
def q35C16 := toC16 q35t.cuts
def q35K16 := toC16 (q35t.kws.map mkKwM)
theorem q35cfg : DagCfg true q35R q35T q35E q35t 0 0 127 9 7 128 72624976668147841 9223372036854775807 q35PM q35QM q35C16 q35K16 := mkDagCfg q35B q35tp (by decide +kernel)
def q35P : List (List Nat) := []
def q35W : Array Nat := #[w4,w0,w1,w2]
def q35d3 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q35l3 : LevelN true q35T 3 q35d3 := levelStep_fast (nl := 0) (nx := []) [] q35cfg (LevelN_nil true q35T 2) rfl rfl (by decide +kernel)
theorem q35L : LowN true q35R q35T 4 := lowSearch q35B q35l3 (by decide +kernel)

def q36T : Nat := 5492223550258957368
def q36R : List Nat := [0,1,2,3]
def q36E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7),(3,4,12)]
theorem q36B : baseOK q36T q36R q36E = true := by decide +kernel
theorem q36s0 : SliceProp true q36R q36T (20560,3,[1,3],true) := mkSlice (w := 4) q36B q1B q1L (by decide +kernel)
theorem q36s1 : SliceProp true q36R q36T (21845,4,[1,2,3],false) := mkSlice (w := 0) q36B q7B q7L (by decide +kernel)
theorem q36s2 : SliceProp true q36R q36T (170,3,[1,2],false) := mkSlice (w := 1) q36B q1B q1L (by decide +kernel)
theorem q36s3 : SliceProp true q36R q36T (43690,4,[1,2,3],false) := mkSlice (w := 1) q36B q16B q16L (by decide +kernel)
theorem q36s4 : SliceProp true q36R q36T (52428,3,[0,2,3],false) := mkSlice (w := 2) q36B q0B q0L (by decide +kernel)
theorem q36s5 : SliceProp true q36R q36T (61680,4,[0,1,3],true) := mkSlice (w := 4) q36B q27B q27L (by decide +kernel)
theorem q36s6 : SliceProp true q36R q36T (255,4,[0,1,2],false) := mkSlice (w := 0) q36B q29B q29L (by decide +kernel)
def q36Z : List SliceD := [(20560,3,[1,3],true),(21845,4,[1,2,3],false),(170,3,[1,2],false),(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(61680,4,[0,1,3],true),(255,4,[0,1,2],false)]
theorem q36Zok : ∀ a ∈ q36Z, SliceProp true q36R q36T a := (sliceCons q36s0 (sliceCons q36s1 (sliceCons q36s2 (sliceCons q36s3 (sliceCons q36s4 (sliceCons q36s5 (sliceCons q36s6 sliceEnd)))))))
def q36C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(5,[]),(6,[]),(0,[]),(2,[]),(4,[])]
def q36t : Tabs := (q36C.map (mkCut true q36Z),[],[[]],[3,4,5,10,11,14],[0,1,2,6,7,8,9,12,13,15])
theorem q36tp : TabsP true q36R q36T q36t := mkTabsP (cutsGood q36Zok (by decide +kernel)) (by decide +kernel)
def q36PM : List Nat := [8,16,32,1024,2048,16384]
def q36QM : List Nat := [1,2,4,64,128,256,512,4096,8192,32768]
def q36C16 := toC16 q36t.cuts
def q36K16 := toC16 (q36t.kws.map mkKwM)
theorem q36cfg : DagCfg true q36R q36T q36E q36t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 q36PM q36QM q36C16 q36K16 := mkDagCfg q36B q36tp (by decide +kernel)
def q36P : List (List Nat) := [[0,1,2,3,4,6,5,10,7,8,11,9,12,13,15,14],[16]]
def q36W : Array Nat := #[w0,w1,w2,w4,w12,w18,w8,w11,w7,w17,w15,w28,w64,w136,w21,w123,w25]
def q36d4 : List (List Nat) := maskRows q36W [0,1,2] [935,1343,679,1911,18765,695,703,711,16595,719]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l4 : LevelN true q36T 4 q36d4 := levelStep_fast (nl := 0) (nx := []) [1,0,3,2,0,1] q36cfg (LevelN_nil true q36T 3) rfl rfl (by decide +kernel)
def q36x4 := toC16 q36d4
theorem q36n4 : 10 = q36d4.length := rfl
def q36h5 : Array Nat := #[8203,796,285,542,31]
def q36d5 : List (List Nat) := maskRows q36W [0,1,2] [71,79,623,1479,671,903,1047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l5 : LevelN true q36T 5 q36d5 := levelStep_fast (nl := 10) (nx := q36x4) (decHints q36P 135 [2181577724999368974,5062862180802498784,2553737960794361872,5917734368893871374,7281798485466487602,1023780660148457526,2482380669271036459,1586305984167949643,7209738928649143310,248711677096996]) q36cfg q36l4 q36n4 rfl (by decide +kernel)
def q36x5 := toC16 q36d5
theorem q36n5 : 7 = q36d5.length := rfl
def q36d6 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q36l6 : LevelN true q36T 6 q36d6 := levelStep_fast (nl := 7) (nx := q36x5) (decHints q36P 26 [797154795228037504,610380111558434]) q36cfg q36l5 q36n5 rfl (by decide +kernel)
theorem q36L : LowN true q36R q36T 7 := lowSearch q36B q36l6 (by decide +kernel)

def q37T : Nat := 12718359414457806976
def q37R : List Nat := [0,1,2,3]
def q37E : List (Nat × Nat × Nat) := [(0,7,6),(1,7,5),(2,7,3),(3,12,4)]
theorem q37B : baseOK q37T q37R q37E = true := by decide +kernel
def q37Z : List SliceD := []
theorem q37Zok : ∀ a ∈ q37Z, SliceProp true q37R q37T a := sliceEnd
def q37C : List (Nat × List (Nat × Nat × Nat)) := []
def q37t : Tabs := (q37C.map (mkCut true q37Z),[],[[]],[7,12,13,15],[0,1,2,3,4,5,6,8,9,10,11,14])
theorem q37tp : TabsP true q37R q37T q37t := mkTabsP (cutsGood q37Zok (by decide +kernel)) (by decide +kernel)
def q37PM : List Nat := [128,4096,8192,32768]
def q37QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,16384]
def q37C16 := toC16 q37t.cuts
def q37K16 := toC16 (q37t.kws.map mkKwM)
theorem q37cfg : DagCfg true q37R q37T q37E q37t 0 0 4095 4 12 4096 68736258049 281474976710655 q37PM q37QM q37C16 q37K16 := mkDagCfg q37B q37tp (by decide +kernel)
def q37P : List (List Nat) := []
def q37W : Array Nat := #[w4,w0,w1,w2]
def q37d3 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q37l3 : LevelN true q37T 3 q37d3 := levelStep_fast (nl := 0) (nx := []) [] q37cfg (LevelN_nil true q37T 2) rfl rfl (by decide +kernel)
theorem q37L : LowN true q37R q37T 4 := lowSearch q37B q37l3 (by decide +kernel)

def q38T : Nat := 5728381055774182456
def q38R : List Nat := [0,1,2,3,4]
def q38E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,3,7),(3,4,12),(4,16,0)]
theorem q38B : baseOK q38T q38R q38E = true := by decide +kernel
theorem q38s0 : SliceProp true q38R q38T (286331153,3,[2,3,4],false) := mkSlice (w := 0) q38B q0B q0L (by decide +kernel)
theorem q38s1 : SliceProp true q38R q38T (20560,3,[1,3],true) := mkSlice (w := 4) q38B q1B q1L (by decide +kernel)
theorem q38s2 : SliceProp true q38R q38T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) q38B q2B q2L (by decide +kernel)
theorem q38s3 : SliceProp true q38R q38T (21845,4,[1,2,3],false) := mkSlice (w := 0) q38B q7B q7L (by decide +kernel)
theorem q38s4 : SliceProp true q38R q38T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) q38B q8B q8L (by decide +kernel)
theorem q38s5 : SliceProp true q38R q38T (572662306,3,[2,3,4],false) := mkSlice (w := 1) q38B q0B q0L (by decide +kernel)
theorem q38s6 : SliceProp true q38R q38T (170,3,[1,2],false) := mkSlice (w := 1) q38B q1B q1L (by decide +kernel)
theorem q38s7 : SliceProp true q38R q38T (11141290,4,[1,2,4],false) := mkSlice (w := 1) q38B q12B q12L (by decide +kernel)
theorem q38s8 : SliceProp true q38R q38T (43690,4,[1,2,3],false) := mkSlice (w := 1) q38B q16B q16L (by decide +kernel)
theorem q38s9 : SliceProp true q38R q38T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q38B q18B q18L (by decide +kernel)
theorem q38s10 : SliceProp true q38R q38T (13369548,3,[0,2,4],false) := mkSlice (w := 2) q38B q0B q0L (by decide +kernel)
theorem q38s11 : SliceProp true q38R q38T (52428,3,[0,2,3],false) := mkSlice (w := 2) q38B q0B q0L (by decide +kernel)
theorem q38s12 : SliceProp true q38R q38T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) q38B q23B q23L (by decide +kernel)
theorem q38s13 : SliceProp true q38R q38T (61680,4,[0,1,3],true) := mkSlice (w := 4) q38B q27B q27L (by decide +kernel)
theorem q38s14 : SliceProp true q38R q38T (4042260480,3,[0,1,3],true) := mkSlice (w := 20) q38B q26B q26L (by decide +kernel)
theorem q38s15 : SliceProp true q38R q38T (255,4,[0,1,2],false) := mkSlice (w := 0) q38B q29B q29L (by decide +kernel)
theorem q38s16 : SliceProp true q38R q38T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) q38B q30B q30L (by decide +kernel)
theorem q38s17 : SliceProp true q38R q38T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) q38B q33B q33L (by decide +kernel)
theorem q38s18 : SliceProp true q38R q38T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) q38B q36B q36L (by decide +kernel)
theorem q38s19 : SliceProp true q38R q38T (4294901760,4,[0,1,2,3],true) := mkSlice (w := 16) q38B q37B q37L (by decide +kernel)
def q38Z : List SliceD := [(286331153,3,[2,3,4],false),(20560,3,[1,3],true),(1347440720,4,[1,3,4],true),(21845,4,[1,2,3],false),(1431655765,6,[1,2,3,4],false),(572662306,3,[2,3,4],false),(170,3,[1,2],false),(11141290,4,[1,2,4],false),(43690,4,[1,2,3],false),(2863311530,5,[1,2,3,4],false),(13369548,3,[0,2,4],false),(52428,3,[0,2,3],false),(3435973836,4,[0,2,3,4],false),(61680,4,[0,1,3],true),(4042260480,3,[0,1,3],true),(255,4,[0,1,2],false),(16711935,6,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false),(65535,7,[0,1,2,3],false),(4294901760,4,[0,1,2,3],true)]
theorem q38Zok : ∀ a ∈ q38Z, SliceProp true q38R q38T a := (sliceCons q38s0 (sliceCons q38s1 (sliceCons q38s2 (sliceCons q38s3 (sliceCons q38s4 (sliceCons q38s5 (sliceCons q38s6 (sliceCons q38s7 (sliceCons q38s8 (sliceCons q38s9 (sliceCons q38s10 (sliceCons q38s11 (sliceCons q38s12 (sliceCons q38s13 (sliceCons q38s14 (sliceCons q38s15 (sliceCons q38s16 (sliceCons q38s17 (sliceCons q38s18 (sliceCons q38s19 sliceEnd))))))))))))))))))))
def q38C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(16,[]),(18,[]),(18,[(3,0,1)]),(2,[]),(16,[(0,0,1)]),(3,[]),(18,[(0,0,1)]),(9,[]),(0,[]),(12,[]),(7,[]),(8,[]),(5,[]),(18,[(3,1,2)]),(16,[(0,1,2)]),(18,[(0,1,2)]),(10,[]),(13,[]),(16,[(2,1,2)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(15,[]),(11,[]),(18,[(1,1,3)]),(18,[(2,1,3)]),(17,[]),(18,[(2,2,3)]),(1,[]),(16,[(0,0,1),(0,1,2)]),(18,[(3,0,1),(0,1,2)]),(6,[]),(19,[]),(4,[(3,0,1),(1,4,3)]),(18,[(1,1,3),(0,4,2)]),(14,[])]
def q38t : Tabs := (q38C.map (mkCut true q38Z),[],[[]],[3,4,5,10,11,14,16,17,18,19,20,21,22,24,25,26,27,30],[0,1,2,6,7,8,9,12,13,15,23,28,29,31])
theorem q38tp : TabsP true q38R q38T q38t := mkTabsP (cutsGood q38Zok (by decide +kernel)) (by decide +kernel)
def q38PM : List Nat := [8,16,32,1024,2048,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,1073741824]
def q38QM : List Nat := [1,2,4,64,128,256,512,4096,8192,32768,8388608,268435456,536870912,2147483648]
def q38C16 := toC16 q38t.cuts
def q38K16 := toC16 (q38t.kws.map mkKwM)
theorem q38cfg : DagCfg true q38R q38T q38E q38t 36 36 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) q38PM q38QM q38C16 q38K16 := mkDagCfg q38B q38tp (by decide +kernel)
def q38P : List (List Nat) := [[4,8,11,0,10,1,12,9,2,26,18,6,17,28,23,32],[20,13,16,33,15,14,22,37,45,21,36,38,40,31,39,46],[3,44,66,27,41,5,7,51,52,61,67,70,73,85,24,35],[42,43,50,54,56,57,58,60,64,79,86,92,25,47,48,49],[53,55,59,63,65,69,71,72,74,75,76,77,78,81,82,83],[84,34,62,68,19,80,87,88,97,30,89,90,91,93,94,95],[96,98,99,100,101,102,103,29]]
def q38W : Array Nat := #[w0,w2,w1,w5,w4,w7,w22,w17,w124,w8,w15,w12,w11,w170,w18,w38,w21,w16,w59,w26,w68,w19,w61,w28,w83,w55,w30,w46,w25,w119,w33,w79,w99,w84,w118,18446727173013237920,18446665703441283256,w116,w63,w45,w169,w105,w338,w204,w64,w146,w136,w109,w123,w71,w224,w157,w110,18446687487515413640,w65,18446462809186172976,18446726691976900656,18446731931837002996,71777167049949428]
def q38d3 : List (List Nat) := maskRows q38W [6,0,13] [231,479]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l3 : LevelN true q38T 3 q38d3 := levelStep_fast (nl := 0) (nx := []) [] q38cfg (LevelN_nil true q38T 2) rfl rfl (by decide +kernel)
def q38x3 := toC16 q38d3
theorem q38n3 : 2 = q38d3.length := rfl
def q38d4 : List (List Nat) := maskRows q38W [0,1,6,8,5] [3462947,31175,53893,539,48149,31,28743,6963,618346,10347,623]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l4 : LevelN true q38T 4 q38d4 := levelStep_fast (nl := 2) (nx := q38x3) [33,36,36,28,12,37,33] q38cfg q38l3 q38n3 rfl (by decide +kernel)
def q38x4 := toC16 q38d4
theorem q38n4 : 11 = q38d4.length := rfl
def q38h5 : Array Nat := #[32791,2091,14412,5197,6207]
def q38d5_0 : List (List Nat) := maskRows q38W [0,1,2,3,4,5] [51471,1935,50503,51023,3495245,27799,919,27795,631,27915,31787,1837,108585,27815,935,28267,31211,27811,1583,1967,1645,2095,77550,615,1135,58285,3359,69719,32158,32219,66461,3423,3479,39837,104861,90647,2327,46679,3547,47838,73559,73543,1871307,127303,3607]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l5_0 : LevelN true q38T 5 q38d5_0 := levelStep_fast (nl := 11) (nx := q38x4) (hExpand q38h5 4 6 16 64 [0x3000052499b66e66611db7a1059ffe850f,0x3cff43f92439420425e26a85a6bc9fd0b,0x1aa17261750b93250df3ffe282d44a7f,0x297a13fd57fe280042b0d528cd4ea45ec0002cd,0xad2421609462168013c4f41c4a31224fa3168c002cf6a1,0x28775721977ddccdd]) q38cfg q38l4 q38n4 rfl (by decide +kernel)
def q38d5_1 : List (List Nat) := maskRows q38W [2,0,1,3,4] [19511,16317,65839,50479,68047,29371,1847]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l5_1 : LevelN true q38T 5 q38d5_1 := levelStep_fast (nl := 11) (nx := q38x4) [17,17] q38cfg q38l4 q38n4 rfl (by decide +kernel)
def q38d5 := (q38d5_0 ++ q38d5_1)
theorem q38l5 : LevelN true q38T 5 q38d5 := (LevelN_append q38l5_0 q38l5_1)
def q38x5 := toC16 q38d5
theorem q38n5 : 52 = q38d5.length := rfl
def q38h6 : Array Nat := #[16671,49703,559,41407,45519,33247,115553,95202,132067,107239,25449,74603,37615,524919,4859,70525,9087]
def q38d6_0 : List (List Nat) := maskRows q38W [0,3,1,2,4,5] [50703,31567,50639,58447,39247,2655,1047,479,471,575,1071,1063,495,487,815,1391,1327,559,751,1007,2031,687,2719,2783,31903,69851,1439,2847,39579,1503,31519,31511,47647,1567,2911,47447,46815,39199,2959,1631,1627,2079,77335,77535,31967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l6_0 : LevelN true q38T 6 q38d6_0 := levelStep_fast (nl := 52) (nx := q38x5) (hExpand q38h6 7 7 128 128 [0xa8b4d800032724dcd30de803df1d,0xe1b6725064f9cd1e1c99bd3418003,0x81f37849c57e92715c4e39272719b78be,0x7478b45dd59361f37a7dbd24def7b8dc,0x7ee50a0bb6f700d30c34200705e5100,0xe18156adb451476fa4f7e89fd2d,0xdb4b6db6db6d0092444440,0x100009245b6a94b6da714b4,0xd1416df49eff94a72a44fffd87148410,0xa16dbc52de296db6db2db6a50e29b,0x64911395a2249222224920b6af2cd0,0x3c50dee96da72da6c39728aed8410,0x14090272f3410b4b796db6db6ec,0x272e9244444909cc0410924a52d,0x272db654aa35b64934e629cc91344df33df34,0xc9222225bcb6de296cb6da96ddf33e69b,0xc92227354449244444924ab5437b,0x83739b6e69c7b7a307c7b60733e6e725603,0x8fe0240fb9c1a1815569b039c90,0x1c0d00d8339d6c007b9f39a3c5cedb,0x7440e5dcd18c78a39248f82be7523923,0x7173c191e29a3c5a555b26c3e734fb7a4,0x1dc927db8e4fb739e812966c190,0x1021a18164bb6f72069c7f8fe8124,0x64e7b0271f8a2d5b4b6d2da2a9e,0x193dfa27e12222db68ab68aa7a4,0xfbf44fcb6da122255f65dbcfb9fe9c53a03,0x7a09c367159ef2e566e49ef742cae5564e3ebb5,0x7cbebbb6ddd96dd8743f6d5567bfda744,0x513fff7d03724449d156fbde6ab6b0e1be5,0x57dfa27eedbc35c888b05e8d9f794154,0x607bdd164026055f2faddbdb3a0dbe,0x557dff474e9089ffe413868749d406c3f0,0x5b06c1ef79f724e6d9e1ab56ef278f70fcf0f,0x1f3f6739e1ffe71feb6ae779fb39ff1e7fdec0,0x2c03674a601c3789e7cfdd2f79f55b6ad,0x36db6db6db402491111000,0x1024916d5f37ef0783fd75fcf80,0x4f9e5806baeba8065bf8035d75d4,0x4039c0000006af560073905,0xd5bbcefd9f078f01aebfebafe3e9403,0x160363e1fce8e1a517a62714e29c50]) q38cfg q38l5 q38n5 rfl (by decide +kernel)
def q38d6_1 : List (List Nat) := maskRows q38W [0,2,1,3,4] [15983,623,16431,1535,1567,15671,311,19487,65647,50287,847,29179,33023,575,67583,1599,29147,1631,1663,20095,895,20159,959]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l6_1 : LevelN true q38T 6 q38d6_1 := levelStep_fast (nl := 52) (nx := q38x5) (hExpand q38h6 7 7 128 128 [0x4141f0d9f388f174d6d107d3b8a318f15,0x2b6d5b6db6db6db78683924444,0x290820849232831fcfed1e1d3db,0xe9a0c0180f0fbe5ab5bf1e3ecfde,0x1cf9bff38ff576d6aadbe1ef3fbc7d41bfff,0xb79f9bcfcdf4ce9ade1d3db7d25fcfe7afedf21,0x790b6f578b0e4cdf2ce7786bae1873fc3ec31e3c5d25eafe,0xbf9eaf1bfb5ea3ae2d71ebf63c789fb3e7d4a19f751,0x3ab99fa4ae39275319979fb478b48e4,0x31ac8e49d51beab1e623e3e956dab6d,0x6db6db6f0d7c35c92222249222224,0x64927bdef7ff65b6fdeeacfa9f541beadc9f9e2d,0x56f42e1e78f37c3fab37ece7dfe3c7fe73c8b91722e1fc3c,0x3d547f7cb56ef7e3c6f79cfb2fdffd8fabe3fbf,0x7fce720393dec86791e72de7dee51cf56ad,0x806c0f78f673eff5d7f0ce75d415d,0x368aa07bc7b2fdfeaff0060f2f5,0x397b267c36ad6ad77a37cdf4b6dbcf8,0x13cfc30f7ef1ff8be79cf8cad5bbde73e,0x87bc1eff1e3ff7d4b39]) q38cfg q38l5 q38n5 rfl (by decide +kernel)
def q38d6 := (q38d6_0 ++ q38d6_1)
theorem q38l6 : LevelN true q38T 6 q38d6 := (LevelN_append q38l6_0 q38l6_1)
def q38x6 := toC16 q38d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38n6 : 68 = q38d6.length := by
  simp only [q38d6,List.length_append,q38d6_0,q38d6_1,wireMaskSize,wireBankSize] <;> rfl
def q38h7 : Array Nat := #[8291,1127,4175,131159,10424,9401,18618,11451,127]
def q38d7 : List (List Nat) := maskRows q38W [0,2,1,3,4] [431,1247,223,207,1279,1311,607,415,703,671,287,383,511,1023,351]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l7 : LevelN true q38T 7 q38d7 := levelStep_fast (nl := 68) (nx := q38x6) (hExpand q38h7 5 7 32 128 [0x1fe07ffffffffffff24592c164d2782c1a0f07,0x60d05650c1983b0683c1e0dffff8fc40fffff,0x3fffffff2b8ce338836330612900200,0x48036088100218205b76c1986306dee0dc7,0x3ff0006540012b96023600220421800,0x1817fff1ffff8ff8ff8ff8ff8,0x1ff8cacb77bdee0d0c8641b6ed8330c60dbdc1bf,0x1e25d2f130988d8d8860864ca67349aee6d37dc320703866e7139,0x1dc320703866e07b867fff1ffff8fc7fff,0x7feaa274000277bdef706864320dff55,0x5541006c11020043040a0dbdc1b8e00,0x5003ff04200220410040bfff8,0x1ff8fffe3fff8ffaaef7bdc1a190c,0x1832aaac1b7b837fff1fffc7fff,0x1e7f3fff0d59e133d2489f00009fc1a190c,0xc18926804504000306618ffc9244080,0x4430409f90fc8649973325561ac3586b0d,0x2ad0a870ec9a2517346879cc0a2110cc42210268ead0a879,0x691987e62110cc42210f692c41883108844220aaccd5,0xaaf7a1e8694aaaad1d55,0x2c3988e2238d63585555554955,0xd2e989604ae9816b5ad3d087ac415,0x2969aa9604e95812ab345555,0x1555569ce69f989eb5ad2aaaeb5a,0x3a7d42a22a580d4ff5685438860c46a98aac44e2050e,0x1ab43aaf8876a1d0281325c32d9ab1458a2cf188b0e7542,0x686ad3988e2238d621d0e876222d61d3a750e88ea2b26,0x778dcda2bb8aec99e9262beb3f631f62b55b8aee2bb,0x6918a7e0926b849262d88be0926bb5ec38aad7d,0x62d188c4589ae131824c5a0588c45e3188167ec6c679,0x12734688b96236035c316814463398cc5a05993ef3b9be779,0x1d924c5b79de623988926b8498b447316249b09,0xc5a33198b124aab38552497a1e8,0xaaaa924b62556c7ad6b44929,0x12495525249604ae9813f6361,0x7c6a8d64b2c6aab66b3924a75028dc6e351bd409946ddce5,0xaa4d0092eddd256b0493613a8dc6f449,0x29274e9263649]) q38cfg q38l6 q38n6 rfl (by decide +kernel)
def q38x7 := toC16 q38d7
theorem q38n7 : 15 = q38d7.length := rfl
def q38h8 : Array Nat := #[1047,18504,585,59,32815]
def q38d8 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q38l8 : LevelN true q38T 8 q38d8 := levelStep_fast (nl := 15) (nx := q38x7) (hExpand q38h8 4 6 16 64 [0x1b1cb79b9ef45e9bd5668ebecedee9eff090,0x19f1f2900]) q38cfg q38l7 q38n7 rfl (by decide +kernel)
theorem q38L : LowN true q38R q38T 9 := lowSearch q38B q38l8 (by decide +kernel)

def q39T : Nat := 13560545395514326064
def q39R : List Nat := [0,1,2,3]
def q39E : List (Nat × Nat × Nat) := [(0,15,14),(1,4,6),(2,4,0),(3,10,2)]
theorem q39B : baseOK q39T q39R q39E = true := by decide +kernel
theorem q39s0 : SliceProp true q39R q39T (21845,4,[1,2,3],false) := mkSlice (w := 0) q39B q3B q3L (by decide +kernel)
theorem q39s1 : SliceProp true q39R q39T (65280,4,[0,1,2],false) := mkSlice (w := 8) q39B q27B q27L (by decide +kernel)
def q39Z : List SliceD := [(21845,4,[1,2,3],false),(65280,4,[0,1,2],false)]
theorem q39Zok : ∀ a ∈ q39Z, SliceProp true q39R q39T a := (sliceCons q39s0 (sliceCons q39s1 sliceEnd))
def q39C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def q39t : Tabs := (q39C.map (mkCut true q39Z),[],[[]],[4,5,10,11,12,13,15],[0,1,2,3,6,7,8,9,14])
theorem q39tp : TabsP true q39R q39T q39t := mkTabsP (cutsGood q39Zok (by decide +kernel)) (by decide +kernel)
def q39PM : List Nat := [16,32,1024,2048,4096,8192,32768]
def q39QM : List Nat := [1,2,4,8,64,128,256,512,16384]
def q39C16 := toC16 q39t.cuts
def q39K16 := toC16 (q39t.kws.map mkKwM)
theorem q39cfg : DagCfg true q39R q39T q39E q39t 2 2 511 7 9 512 18049651735527937 9223372036854775807 q39PM q39QM q39C16 q39K16 := mkDagCfg q39B q39tp (by decide +kernel)
def q39P : List (List Nat) := [[0,1]]
def q39W : Array Nat := #[w4,w0,w1,w2]
def q39d4 : List (List Nat) := [[w4,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q39l4 : LevelN true q39T 4 q39d4 := levelStep_fast (nl := 0) (nx := []) [0,0,0,0,0,0,1,1] q39cfg (LevelN_nil true q39T 3) rfl rfl (by decide +kernel)
theorem q39L : LowN true q39R q39T 5 := lowSearch q39B q39l4 (by decide +kernel)

def q40T : Nat := 5492365112381066488
def q40R : List Nat := [0,1,2,3,4]
def q40E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,4,12),(4,6,22)]
theorem q40B : baseOK q40T q40R q40E = true := by decide +kernel
theorem q40s0 : SliceProp true q40R q40T (1347420160,3,[1,3],true) := mkSlice (w := 20) q40B q1B q1L (by decide +kernel)
theorem q40s1 : SliceProp true q40R q40T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) q40B q3B q3L (by decide +kernel)
theorem q40s2 : SliceProp true q40R q40T (21845,3,[1,2,3],false) := mkSlice (w := 0) q40B q5B q5L (by decide +kernel)
theorem q40s3 : SliceProp true q40R q40T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) q40B q7B q7L (by decide +kernel)
theorem q40s4 : SliceProp true q40R q40T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) q40B q9B q9L (by decide +kernel)
theorem q40s5 : SliceProp true q40R q40T (2694881440,3,[1,3,4],true) := mkSlice (w := 5) q40B q11B q11L (by decide +kernel)
theorem q40s6 : SliceProp true q40R q40T (11141120,3,[1,2],false) := mkSlice (w := 17) q40B q1B q1L (by decide +kernel)
theorem q40s7 : SliceProp true q40R q40T (11141290,4,[1,2,4],false) := mkSlice (w := 1) q40B q13B q13L (by decide +kernel)
theorem q40s8 : SliceProp true q40R q40T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) q40B q16B q16L (by decide +kernel)
theorem q40s9 : SliceProp true q40R q40T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q40B q17B q17L (by decide +kernel)
theorem q40s10 : SliceProp true q40R q40T (13369548,3,[0,2,4],false) := mkSlice (w := 2) q40B q21B q21L (by decide +kernel)
theorem q40s11 : SliceProp true q40R q40T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) q40B q0B q0L (by decide +kernel)
theorem q40s12 : SliceProp true q40R q40T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) q40B q24B q24L (by decide +kernel)
theorem q40s13 : SliceProp true q40R q40T (4042260480,4,[0,1,3],true) := mkSlice (w := 20) q40B q27B q27L (by decide +kernel)
theorem q40s14 : SliceProp true q40R q40T (4042322160,5,[0,1,3,4],true) := mkSlice (w := 4) q40B q39B q39L (by decide +kernel)
theorem q40s15 : SliceProp true q40R q40T (16711680,4,[0,1,2],false) := mkSlice (w := 16) q40B q29B q29L (by decide +kernel)
theorem q40s16 : SliceProp true q40R q40T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q40B q31B q31L (by decide +kernel)
theorem q40s17 : SliceProp true q40R q40T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) q40B q36B q36L (by decide +kernel)
def q40Z : List SliceD := [(1347420160,3,[1,3],true),(1347440720,4,[1,3,4],true),(21845,3,[1,2,3],false),(1431633920,4,[1,2,3],false),(1431655765,5,[1,2,3,4],false),(2694881440,3,[1,3,4],true),(11141120,3,[1,2],false),(11141290,4,[1,2,4],false),(2863267840,4,[1,2,3],false),(2863311530,5,[1,2,3,4],false),(13369548,3,[0,2,4],false),(3435921408,3,[0,2,3],false),(3435973836,5,[0,2,3,4],false),(4042260480,4,[0,1,3],true),(4042322160,5,[0,1,3,4],true),(16711680,4,[0,1,2],false),(16711935,5,[0,1,2,4],false),(4294901760,7,[0,1,2,3],false)]
theorem q40Zok : ∀ a ∈ q40Z, SliceProp true q40R q40T a := (sliceCons q40s0 (sliceCons q40s1 (sliceCons q40s2 (sliceCons q40s3 (sliceCons q40s4 (sliceCons q40s5 (sliceCons q40s6 (sliceCons q40s7 (sliceCons q40s8 (sliceCons q40s9 (sliceCons q40s10 (sliceCons q40s11 (sliceCons q40s12 (sliceCons q40s13 (sliceCons q40s14 (sliceCons q40s15 (sliceCons q40s16 (sliceCons q40s17 sliceEnd))))))))))))))))))
def q40C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(4,[]),(9,[]),(14,[]),(1,[]),(16,[]),(3,[]),(12,[]),(7,[]),(17,[(3,0,1)]),(17,[(0,0,1)]),(8,[]),(10,[]),(13,[]),(0,[]),(17,[(0,1,2)]),(17,[(3,1,2)]),(17,[(2,1,3)]),(15,[]),(6,[]),(17,[(1,1,3)]),(17,[(2,2,3)]),(12,[(1,0,2)]),(2,[]),(17,[(2,1,3),(0,0,1)]),(11,[]),(12,[(0,1,3)]),(5,[]),(17,[(3,0,1),(0,1,2)]),(17,[(0,1,2),(3,0,1)]),(17,[(2,2,3),(0,4,1)]),(17,[(0,1,2),(1,4,3)]),(17,[(2,2,3),(3,4,1)]),(17,[(2,2,3),(0,1,2)]),(17,[(3,1,2),(1,4,3)]),(17,[(2,1,3),(2,2,3)]),(17,[(1,1,3),(0,4,2)]),(17,[(2,1,3),(3,4,2)])]
def q40t : Tabs := (q40C.map (mkCut true q40Z),[],[[]],[3,4,5,6,7,10,11,14,15,19,20,21,26,27,30],[0,1,2,8,9,12,13,16,17,18,22,23,24,25,28,29,31])
theorem q40tp : TabsP true q40R q40T q40t := mkTabsP (cutsGood q40Zok (by decide +kernel)) (by decide +kernel)
def q40PM : List Nat := [8,16,32,64,128,1024,2048,16384,32768,524288,1048576,2097152,67108864,134217728,1073741824]
def q40QM : List Nat := [1,2,4,256,512,4096,8192,65536,131072,262144,4194304,8388608,16777216,33554432,268435456,536870912,2147483648]
def q40C16 := toC16 q40t.cuts
def q40K16 := toC16 (q40t.kws.map mkKwM)
theorem q40cfg : DagCfg true q40R q40T q40E q40t 38 38 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) q40PM q40QM q40C16 q40K16 := mkDagCfg q40B q40tp (by decide +kernel)
def q40P : List (List Nat) := [[4,7,1,3,2,6,13,11,5,8,18,14,0,23,19,25],[12,26,27,15,22,30,33,21,41,42,38,45,51,32,46,52],[17,43,31,35,40,44,53,54,69,197,39,47,50,55,56,57],[58,9,80,81,84,149,48,59,63,98,100,103,152,167,169,170],[172,175,49,61,65,10,71,72,87,88,89,101,102,104,114,125],[126,134,137,140,159,174,176,179,183,198,199,213,64,66,67,68],[73,75,97,106,108,109,110,116,119,121,124,129,132,133,142,147],[16,154,157,163,173,177,184,194,200,202,203,214,216,221,225,60],[62,74,79,82,83,86,91,94,96,99,105,107,113,115,117,118],[130,135,136,139,155,156,164,20,165,180,181,186,188,191,193,201],[204,210,215,220,224,70,76,77,78,85,90,92,93,95,111,112],[120,122,123,128,131,138,146,153,158,161,162,168,182,185,189,190],[192,195,196,206,211,212,218,219,222,226,229,234,237,127,141,143],[145,148,150,151,160,166,171,178,205,207,208,209,217,223,28,227],[230,231,232,233,235,236,247,248,249,259,260,263,264,265,266,267],[268,144,187,228,242,255,256,269,270,271,272,274,281,287,288,289],[291,294,299,305,308,309,314,319,320,323,327]]
def q40W : Array Nat := #[w0,w2,w1,w4,w5,w8,w6,w10,w7,w13,w12,w11,w18,w9,w23,w25,w66,w16,w19,w51,w14,w69,w20,w28,w15,w34,w31,w33,w82,w53,w64,w30,w26,w47,w36,w78,w35,w74,w62,w17,w114,w160,w22,w120,w57,w132,w151,w21,w48,w39,w72,w79,w43,w44,w71,w109,w233,w178,w80,w188,w38,w88,w102,w136,w56,w100,w46,w297,w96,w101,w106,w301,w73,w60,w127,w128,w93,w105,w61,w225,w121,w186,w228,w159,w210,w134,w92,w41,w107,w213,w116,w63,w45,w145,w95,w27,w113,w176,w251,w252,w253,w83,w59,w55,w123,w138,w126,w294,w171,w152,w207,w229,w177,w149,w260,w97,w139,w110,w298,w300,12261800035689867818,w211,w340,w133,w212,w161,9802234159195260936,4901117079597630468,w305,w307,w308,w309,w268,w310,w172,w269,w175,w68,w169,w205,w293,w250,w137,w292,w158,w146,w125,w147,w99,w84,38281180957114504,w206,w226,w254,w227,w255,w185,w111,w256,w257,w295,w187,w296,w148,w208,w258,w259,w230,w209,w261,w262,w263,w264,w157,w299,w265,16927342153366634496,w339,6126114870225294596,w85,w302,w341,w342,w153,w231,w232,w266,w343,w86,17307598285597372656,w344,17577830755976937456,w89,w303,13892478953765732352,w304,w345,12320347380615129770,w306,w162,13477790489621740298,13477227531078253320,4968671348901823556,9278682713752371396,w214,8084226246595113200,9277415234543288320,w267,w346,15042110719849943040,w347,10000958525046164170,6180158890400044484,w348,12266303704037763642,12306836719168826058,w311]
def q40d2 : List (List Nat) := [[w53,w13,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l2 : LevelN true q40T 2 q40d2 := levelStep_fast (nl := 0) (nx := []) [] q40cfg (LevelN_nil true q40T 1) rfl rfl (by decide +kernel)
def q40x2 := toC16 q40d2
theorem q40n2 : 1 = q40d2.length := rfl
def q40d3 : List (List Nat) := maskRows q40W [0,29,1,5,9,14] [176717377,183135297,3847,506115,824,23,153826,97890,547,181891,40028872,199685,42903620,70220872,67013185,371205,57048,32547521472,64201,8601,239252,413699393]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l3 : LevelN true q40T 3 q40d3 := levelStep_fast (nl := 1) (nx := q40x2) [14,38,38,38,38,38,14] q40cfg q40l2 q40n2 rfl (by decide +kernel)
def q40x3 := toC16 q40d3
theorem q40n3 : 22 = q40d3.length := rfl
def q40h4 : Array Nat := #[7203,2101,11846,9799,32799]
def q40d4_0 : List (List Nat) := maskRows q40W [0,1,2,11,4,8,6,29,20] [11537,22789,456516,9806,6485003,23825,43269,8012,10060,23699,6720523,4041873,882682889,1123854,674827,147229208,5779,3799051,1570318,677452,7829,147672073,6805,316993545,199,8270,673923,102535,4227,341120515,1574435,35367,22448661,13925,2909219,44645,7483953,1593891,34405,7499285,1584675,36391,1130531,674851,4581907]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l4_0 : LevelN true q40T 4 q40d4_0 := levelStep_fast (nl := 22) (nx := q40x3) (hExpand q40h4 4 6 16 64 [0x1cc4c19c1ede64b392244c19c1f42d19d2,0x1d267d3ab5ead9ab5ecb7b756cdbbb76adfbf5ed5a34096b,0x1376f0]) q40cfg q40l3 q40n3 rfl (by decide +kernel)
def q40d4_1 : List (List Nat) := maskRows q40W [0,1,2,3,4,5,6] [25879,256163,926099,368021,79332129,80057734,262535,5319,253254,1145123,1145095,977827,5665543,398603,26135,1900693,8775,644294,644273,85807107,644193,400139,85811203,1316374,618771,1232647,395531,8875,1314965,617361,1231237,561605,9038,1956812,3240396,369321,728387,573077,158553091,416907,158556931,281486,281385,309432,536974]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l4_1 : LevelN true q40T 4 q40d4_1 := levelStep_fast (nl := 22) (nx := q40x3) (hExpand q40h4 4 6 16 64 [0x7870e071e5cedf3e3cb9835b3a0ce0dd3a71ea76,0x7b76]) q40cfg q40l3 q40n3 rfl (by decide +kernel)
def q40d4_2 : List (List Nat) := maskRows q40W [0,3,1,2,9] [823431,74650412,98286,28944874,9257386,9257411,74644649,100199,6607,9452739,4175,33624483,727,98375,1444743,316725061,907591,1458695,307723,9961891,4207,42515,6735,4239,1111,1472107,109662889,42643,26020649,9181187,2333,542,2749,2118506721,928167,1629,2423,43763,4317,2455,45779,42355,90899,4279,573]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l4_2 : LevelN true q40T 4 q40d4_2 := levelStep_fast (nl := 22) (nx := q40x3) [19,55,50,55,51,54,27,54,55,13,27,56,56,53,4,14,57,57,42,13] q40cfg q40l3 q40n3 rfl (by decide +kernel)
def q40d4_3 : List (List Nat) := maskRows q40W [1,0,3,5,2,6,16,15,7] [5195,3241995,1132557,5261,271229505,3814919,1694222,1470990,20043,804535813,3691052,33038,27219,27285,23665171,20803,3858179,3923975,3244810,63758,3914254,8162311,23776787,33429,37391,6986,69666914832,1466122,1467660,7052,1468942,13957139,348937219,9860627,7251,7317,23924773,16497,241,21555,3253297,15025,29235,65201,65713]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l4_3 : LevelN true q40T 4 q40d4_3 := levelStep_fast (nl := 22) (nx := q40x3) [58,58,58,11,19,4,48,14,23,18,58] q40cfg q40l3 q40n3 rfl (by decide +kernel)
def q40d4_4 : List (List Nat) := maskRows q40W [1,0,2,4,7,41,16,5] [55055,8237,32327,8275,55311,23111,14419,4141,179,9155,34606,34855,55,3189261,3185165,14739,278797,49580549,238482,256402]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l4_4 : LevelN true q40T 4 q40d4_4 := levelStep_fast (nl := 22) (nx := q40x3) [4,58,4,11,4,19,59,11,59,14] q40cfg q40l3 q40n3 rfl (by decide +kernel)
def q40d4 := ((q40d4_0 ++ q40d4_1) ++ (q40d4_2 ++ (q40d4_3 ++ q40d4_4)))
theorem q40l4 : LevelN true q40T 4 q40d4 := (LevelN_append (LevelN_append q40l4_0 q40l4_1) (LevelN_append q40l4_2 (LevelN_append q40l4_3 q40l4_4)))
def q40x4 := toC16 q40d4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n4 : 200 = q40d4.length := by
  simp only [q40d4,List.length_append,q40d4_0,q40d4_1,q40d4_2,q40d4_3,q40d4_4,wireMaskSize,wireBankSize] <;> rfl
def q40h5 : Array Nat := #[28871,8399,37139,341,53654,6551,2393,39259,47453,51551,524463,26931,16757,14774,4535,22843,12607]
def q40d5_0 : List (List Nat) := maskRows q40W [0,2,11,1,4,20,6,3] [5171,3507,235,2355,5043,227,9411,2382,4895,4687,5661,11279,9267,3895,3383,111,4919,41527,103,11805,21519,2020885,2030599,9287,6175,7967,560911,2575,617758,337693,8735,3918,338711,839183,727063,727567,3599,1615,342555,7707,4127,336909,41867,2402713,11211]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_0 : LevelN true q40T 5 q40d5_0 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x750613a313319ffaf89e0cf274a83366f3184ea16,0x1ffd6a16f259ad451eef85bc7c19fe0450d4f44,0x289ed1ffe06db7ff37bffc0df4c8a5229da1b,0x9df73a89898aba0cedf71ffa89ffddc3b50613a,0x98ad8cffd7c59ad419e493a8b60c641916c2d14edad6a2e,0x60cd7bbe16f1f067f811742d1792630074751593a,0x3064183f43ff5167fbb80ff27462bd419ad462632,0x41d41835f167feb5fa1ee681067c18e6b4419ed,0x23ffc02efdd9e1e1600001c23358468633,0x6358db68d23586d91bc53d16b7ff6da338e1ed6c731d46b1cc766378ce3b,0x3b479b47b1ebc7fb8078003c470f8fbf68fe348e58640,0x1df78bc932088d8c751e47c092242259bc7f2019089f,0xf925a4c6823b8f401d99dc1aaeda43]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_1 : List (List Nat) := maskRows q40W [0,8,1,2,4,6,7] [2991,4895,3483,6543,3375,112911,6319,391183,314775,7855,8603,21007,1201303,5551,3103,3999,280463,1295,310551,168855,1487,6687,5007,171671,363547,1743,1327,10415,1807,10543,3631,815,7071,3655,8463,172701,5277,2079,847,839,21199,1359,4495,14543,132893]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_1 : LevelN true q40T 5 q40d5_1 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x3223245f6309d48dff23f92c648be496be4591db240,0x3d24b7f243122491d2549722bdb2649ba249d0928c9809,0x9322f9278b59d2749fecdfc3c001ef9425194252,0xedb4a2b78de5325604995255953695a57962570f5a1c0ff,0x79eb0125c9cf7b650965f2d76d2dca2659f265000b49,0x132c82779718cd49b294aba95a5a6cbaddd92dcbbc65c6f79,0x9261b86e51979b2b81dcf016fe0005a5812f4bfcd,0xb37]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_2 : List (List Nat) := maskRows q40W [0,2,3,1,4,6] [4015,87709,1075927,10719,4975,4379,70208083,322139,322091,18571281,39625173,196813,85229,1595535,7311,5039,10767,281499,10847,7391,965135,4431,2479,86173,280787,378327,183127,4511,1775,978391,387607,1606231,1620183,1767,6311,713167,184655,86989,365787,364185,365579,79360595,364075,7519,39625365]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_2 : LevelN true q40T 5 q40d5_2 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x1dbe6030db190dcc3beec67c37316a63f24e8998990dc36c,0x6649966399a6499e0581575cc367444cba99c6a681348cc1300,0x3224cc3a671cae1ddd99b772b8295983bba61,0x3354d7366ee53245f57cdbf22ffe63b326edbfd53698166e,0xea6f274670633ff5f38ce5e4b34c77e98c63273f,0x19cbe73d99a9d19a77e99a62faf74ebeef91ff3e72ff,0x732749d7dbff9988ce77cecd2bae5a4cdd8d9da61,0x66a9bd8edf73359d4e04930df4efdfff366fbfea71ff,0x5dc3b5a98a7898e7274ef3cef3c31ca83276]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_3 : List (List Nat) := maskRows q40W [3,0,2,1,4,17,6] [21903,727307,170827,3127,22047,22175,1327,309405,168883,22303,6831,1118621,6199,226471,15135,2511,2509,169879,531215,6382,1839,5863,871,10191,168483,15263,22415,173463,1312527,12747,7439,615323,2895,614923,3323419,1621259,2891,1229199,15391,561175,559375,37057939,564247,121887879,22543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_3 : LevelN true q40T 5 q40d5_3 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x7dfee52b3327ac1936e64f60490279e9b918cdd4e,0x67c5a7ddf79f27e814cfb3f3193fedbcfe776501b453ded8a7a81e,0x33273794a8a1b3e50541b5b426a659fa84a14f2f4019f285e4a1a81,0x333504fa1f286a0fe16f99e7da128786caeb986c8293e8a161bcc,0x3bb1caee7510e47773b90c18bea892ec3d448ee,0xf6666707515dc3b872226fb9a2e8cee73fa77,0x1a328de3cae52eb9ee3c68c1b9a2e05a3bbbba8fa3a90,0x3d0da2455dc9d3bd1d48c19dc9ddbfbba92817772a93a2e92,0xd28eca329581693a54c19ca552cf]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_4 : List (List Nat) := maskRows q40W [0,3,2,1,4,10,9,23,30] [1572879,487450119,148229639,148230147,51279,90671,51791,42558,17467,41111,41039,407,207,3251,36399,7831,6807,3727,19095,3223,4239,36495,36367,36925,8254,32535,335,37149,62237,8478,3855,4367,43581,91183,32335,702003,7275,7215,7211,14443,3179,7247,7243,30287,62543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_4 : LevelN true q40T 5 q40d5_4 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x1a5df946cf2ef833295261b2852894ccc430d834a8f,0x38a52a98a6698a69494de5378a7ab129c553aeca75753a4fc,0x38e7d35aa7b954fd33aa7853eca6b7577c41c4d41d50e2aa0,0x443f8b54398acccc7bf1d8f01efccca896ca6ea3,0x118f766548f01cfcca971f530ca9ea8]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_5 : List (List Nat) := maskRows q40W [0,3,1,2,5,4,10] [280975,364047,283791,282631,1311,1303,2035,1779,198983,983,2285,1111,2293,3829,4214,2166,5001517,425259,369451,201999,423567,367759,5015,925223,201160846,922803,367027,922631,921751,923061,2875149,8251,231439,6815,1118381,1118254,1117207,964525,949647,949775,949767,392591,419483,811193,15931]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_5 : LevelN true q40T 5 q40d5_5 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x319e53154d5510894332abc8872ac0b53f956d5d53beafac332349467d,0x1a5732a5aa2a9aab68d6a9db6daaac7ed10d39aab39221a773558d5ba,0x6aeac6afac18afe8817acab3ad2b52bae6542621caceb4ccaca204,0x6b6adeb3adf6ad31f831ef01f5b3f6886b7ad4958712d,0x555c570bd7236aea21debbeae6bcae92bc69c886b84debdef88298e,0x12daf54a5d78ddb4c57c91c56db47354d6f5feac0]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_6 : List (List Nat) := maskRows q40W [0,3,2,1,12,7,5,4,24] [7783,7779,3914255,53293,28558,5372043,14635,7269391,34063,15245,8590,24779,363,33359,8172559,37391,24623,92175,62109,8350,28318,92703,53807,7199,3671,18999,14395,33823,15005,123,8917,15061,16598,8406,119,115,17951,54317,9626639,44047,27695,27691,9626635,825871,825863]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_6 : LevelN true q40T 5 q40d5_6 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x2bb6bfb0121b48eda911e655360e57cb5824acb77436d3611,0x61bb0b2c273cc36ec6586efb1156296d8b911b5db58962a9ee,0x2b6639f6158ae53dea539cf7b9cf7a95b6d5544711a1,0xd8c6c7b22c7b26ca5d75d786e1b44ccb1ac8b26ca8f657aaacb962cb256,0x15bb91148e6e62222229166b51148a5d7596,0x145966b51116591116f927fc0]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_7 : List (List Nat) := maskRows q40W [1,0,2,3,6] [5854,343279,5887,5915,2399,2395,101103,1919,71215,760719,70683,42203,5951,5983,44475,1623,2839,2431,101135,572495,99279,99271,100487,100079,103663,98863,42319,6047,6079,6111,4023,6135,6171,2463,2459,2863,6191,1791,42423,567,42807,951,42909,42397,543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_7 : LevelN true q40T 5 q40d5_7 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x29e8889ed1ffe0250c9b0eeecce763a68e,0x5ddceee709a3bbf268c7d9832a7c7a3f36488621e,0x7bfbbbbaa37ffff7fff80f75498e134cf73460,0x23b9f5187d9b3dbdef1fee1673c3c001e2cea92cf,0x10fb4221efc763f1ddffdddd663ffbfffc04,0xa06e66666d953be0c6b52a77c1968a2222418259cc,0xe63c29598fc0f18fc18afb4ad3ab7bad4eeee,0x7aacb3fad5b5aaefb5ffffc0b4ad5882afb4ed6dab0fe8fe5b]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5_8 : List (List Nat) := maskRows q40W [1,0,2,3,7,4,5,15] [1933,6140679,6196487,49679,49935,21279,4981007,1734439,956967,3129639,4519,10855,4439,4435,10791,4375,1737511,1626663,3132711,7591,14695,7507,14631,1738285,8027,32335,8283,23119,14509,14427,219,32679,32935,159,2651,9035,28763,15135,50199,33055,50463,50711,50975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l5_8 : LevelN true q40T 5 q40d5_8 := levelStep_fast (nl := 200) (nx := q40x4) (hExpand q40h5 6 8 64 256 [0x1b62d952a9fb4077766667b7ff3310354acc0d,0xe666620565b54e5b677ac6d2d1b73addb7badfb819bdc3699,0xb2dbb87571124dbb7077137135ad30dd5b71b6c6037dee4,0x7572f6b56a75cdd7377771ab01af3896dbd73b3563daba,0x12efb6bdccdee8b5b5bdcf745d2d3fe49ba49ab857f640,0x218cb5fc9ba9a69db71c96e96d5f64a622f6fbb6baec5baaeb,0xb4e58b5c5c05a8bd61656f745b0cb86d93c94fa3f2ec4ccc,0x1b8c6664439825e02c1b2d21e69886ed475d8bbc970e,0x3c1b76af0f635ceeee70ee0d3d8e]) q40cfg q40l4 q40n4 rfl (by decide +kernel)
def q40d5 := (((q40d5_0 ++ q40d5_1) ++ (q40d5_2 ++ q40d5_3)) ++ ((q40d5_4 ++ q40d5_5) ++ (q40d5_6 ++ (q40d5_7 ++ q40d5_8))))
theorem q40l5 : LevelN true q40T 5 q40d5 := (LevelN_append (LevelN_append (LevelN_append q40l5_0 q40l5_1) (LevelN_append q40l5_2 q40l5_3)) (LevelN_append (LevelN_append q40l5_4 q40l5_5) (LevelN_append q40l5_6 (LevelN_append q40l5_7 q40l5_8))))
def q40x5 := toC16 q40d5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n5 : 403 = q40d5.length := by
  simp only [q40d5,List.length_append,q40d5_0,q40d5_1,q40d5_2,q40d5_3,q40d5_4,q40d5_5,q40d5_6,q40d5_7,q40d5_8,wireMaskSize,wireBankSize] <;> rfl
def q40h6 : Array Nat := #[2247,22795,29005,39310,24975,14551,8415,26915,12583,4395,6447,37233,434,47539,16757,10615,1048831]
def q40d6_0 : List (List Nat) := maskRows q40W [2,0,1,4,3,11,8] [2719,2715,4635,111,109,2351,2607,1727,951,2735,2731,4655,4651,1455,1967,1711,935,4783,815,1063,17823,17943,2540311,18079,18199,5535,3023,3407,1503,983,1111,7887,5583,1487,4303,1743,967,3663,847,1095,7967,9887,644111,645023,365727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_0 : LevelN true q40T 6 q40d6_0 := levelStep_fast (nl := 403) (nx := q40x5) (hExpand q40h6 6 9 64 512 [0x11a0c0006b8980000d09d70b713ea952e289,0x2db6eddb604cccce5948000e29000,0x10c000713000096dbe2ae16d6a78ae6665b,0x16db6db999903600def7bdef7bdef7b,0x77bdec0006806000006db9e2c9999,0x2db6dd3a75aad54d486181ae29035a,0x448969ad2d253c5a94ca6c50aaaaa,0x35555554000000000036db6db,0x5cccc8a0c01bd8a13c2dae2eaa5c5f2dba,0x69b604d4d50a547d53754f8c00aa99,0x1aa9e3114c0d713007e8f96db1540550e27,0x77a4a72c8a54c49a678a38ae671c5939ce6929,0xae2d9349a78be4f94631c8683000d7190d09,0x78cf85b8d385b8b952e3596db6db6c099999999,0x20714800060719000096dbe36e16e37e169e3899,0x332db6db6dcccce85247b6dbd3e39,0x4099999d4f1d0d3006b8c80d1e7e8f96db,0x5b99991c64347e8f6db7c7733333c780680,0x2c00000db73c7b3332db6d8629a,0x2db6d25ae3ee3fd7201b9064d32649ae42493e43,0xb638b8569719eb4b4df2225a99cf90925a48e,0x1e454b5c8dc8e703e86971fb67a59cce7a5c687e92,0x5247f24724f0c4e739ae2d526934f1af1c49fc7aa567c826,0x26e19e4acf86733d249722a491e6e4b33d061b7a,0x147ad1e79b4dbd4c99bd36c7263e4d6c0e3f,0x14b93b4db34c99e9b6f90df237247259b4db66e4f,0x5b6f825b6db6db6db6cdc826318cdb,0x2f91f86b927869cb318c66dbe4f6a850aaa410,0xa49556f5adf0d97286459644f4dd2aaaaaa,0x1aaaaaaaaaa5925924924922e502222,0xeb5ad6b5ad36c99704b7c34623728114413bb,0x178238a5b38200001254a926ddb,0x6db0272ca40002000000000592,0x15924924926db6e6665b6c5550,0xba7554ea9848556f5ad96591728be5227a,0x16d915002eb5410e1b143434244f29cb,0xe9b1410e541406b9540d680920279580a,0xbad54f2bcbd374285f288a14f962522cb29,0x328a0b9488e2c72c970c94ae2d49729972b91c4714a,0x79639689b65046776c8e2c36c9b64c9b,0xb6c9972c1a5b3a9d553a75aa2e5b7ca882,0xf2e1553d36c89eb4deb975b2e5e6e49d3a,0x5d3aad504b86eab5ad68a64b97f86f980b5ae1b22,0x91572a506b96f97da4b5cc3cc5ae63e1ce649e1c92e1d49a,0x52e65e66e67e1cae1b14d24f9a1e9b926cdcd2d3e1b,0xb4924f9a9bad0ad2e626cf48e993b4b5a,0xe92496b9af9b0e2e192e595c5a8b970b9808e23912e6de64,0x3c33cddc33cde770cf381c9249247738f391cdbd53ad732b,0x79cd35ce267a6db66e746f4d9b9d5b9275ceda,0x79df5aaae624b9e35a6ce9939bd6b5ae66e6ad735f391da,0xb7ae793b9e8e39b6462e7b26f86c8e23b9f3990c6e7de1ae67,0xb7c34770d7361c44471b9f8c73e74e79e7a600e1b1400a,0x14ab7cffc37b9cb29000e1b6386c37d012fa05b1a,0x40000e82d741ae1b5d092dd5d5b604e5948e1b,0x4500362ba144f436ba1eba225b7ae89aaab6c0,0x1e82d84386fa185672386f86c0ae8a]) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_1 : List (List Nat) := maskRows q40W [0,3,2,1,4] [160687,42619,2527,51791,4591,1247,895,887,3159,1647,182045,182207,91551,181615,42715,649007,4639,655983,77343,279647,126391,639,49423,42455,2559,56399,662959,1535,3195,735,731,1423,139903,140343,139759,42519,139791,79967,704959,558463,77535,799,216639,1023,439871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_1 : LevelN true q40T 6 q40d6_1 := levelStep_fast (nl := 403) (nx := q40x5) (hExpand q40h6 6 9 64 512 [0x1999ce7394ba024a7a12713ca73133d1133263666,0x3d166e8cdd556f554eeeedf40edbdb33d3d744b,0xbd745746183142a9d5555d3a7554805b,0x75adf469747645964577ad74795d988c53124446,0x4a662332e8e22e192e90e8f44a67047153aaaaa,0x1aaaaaaaaaaabbbb2e8e2222d6b5abcaef2,0x377777ad6b40003952800395058e911202,0xd52df49749efa527a5729cb29bbe969be97bb1a1600,0x1006ba600000d09d74cf4d6ba6d749ae9c9bbbbba,0x1babb02666672ca400072a8000b000,0x474c00009bbbbe9de9ee9fea09ea19999bbbbbbbb,0x6ee666400068000000002eeef7b,0x77b9ea29999bbbbddddddddef7bd8000e56,0x4000000002eeee7a566664eea3ea43af2bb,0xe577777d4b733322ba147488a1ae98000aea6aa,0x1a7d4e05554f54754ebaaa5b7a6fa67610eabc751f548,0x359c83fa4c50e9ade3a93ab266673ead99cfa5652e9692,0xccf4e750cce3a8a739e5799989eaa9988ce3aba3abf57a,0xd553bbb77d2f777bddddc752bd36f4f5aeac,0xf57c111188c491a648c5831494c11a64c6,0x200d0a003bb74954e594800698d8,0xef67cb73339ce7291f312692938d33899,0xcc98c2bac37d6355d65d673d68bad686f8595575b4f5bf5c2e16,0xeba1b5bd8e161a3b5c2dad6b7be163bae785bae8e1c2c06b858e,0x8e2e142ab8baaaaba1eb545555d6377d76b8a801a,0x1459645d69d71c2dad6baf0baf48b5d7dd7e5d805c5e5d1053892,0x24533d67d83d8476645c33c2c775e175ea2448eec3ec422899,0x11a6385b85b7b17603d37d12def6f5d6afafb5d866,0xeaedb3762b6e850aaaeb15c36bb10aaac0b2,0x39644f4db264db6c997599bae8eebf22e1a966,0x12286d9dd8aeddb73339ce7291d312692,0x339c9d26999c4c98c7815542abb1aecf07a,0x2b601e5d8f9165911f55555d4d5bd9fbd9e5bec8ec9,0x953aaaaaaaaaaaaaaaabbbbdef7b2eca2,0x9115dddddddddddef7bd8aaaa63b192e1b,0xd50bb1c365d979165913aaaaaa7d4f55becc6cf,0x7b34b7bded97673644eaaaaba9fb3f86cfe1bdef7b2ed0,0x244455c6155555555baaaaadef7b2ed12222,0x3bdef755555c6355555555d5155555ba2ec722,0x1222ecb2222def7bed2318fdef7bdef7baed3aec6becc,0x63b4a876a6fb567b5b7ad9fbdecfdecfd6baa41e06b7b,0x9f8ed73fb6307e0888b867b648b3ec7248f228eca22ecded1,0x664f22eaa929c4cf6af6d76de0fc63b71ec698079fb,0xef6f7d91bbbbdef6f4db7dacfb730f1dbad932,0x7868bb248a2088dd96dddd93ece6d9136d93,0x2fb54ddb1896dbc76eba1dbc5dbf01f28d3ee02e1eee1ee2ee3,0x77dc98ee3ee5df7370ff73daee88e3ee61eb0ed4142bba7baad5aeebe1feec,0x3ddaad5f7770ff0f772f0ff0ff77e7de1970fe5967de2f7de47f72f79f7a70f0ef5,0x3555dec077bf101e7f72f0fe79659f1ff3177c70f77cf0f77d3e1fb51df7b,0x3de7df98efd]) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_2 : List (List Nat) := maskRows q40W [0,2,1,3,4,10] [687,655,1023,895,495,2431,1853,447,445,559,9303,9367,9435,6559,6555,9487,3359,2511,461407,183519,460879,85853,6615,9559,4127,3407,86303,558607,2207,209743,84699,209807,9623,6679,350623,85343,3103,113231,4175,2107615,433375,2121567,6751,181839,183771]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_2 : LevelN true q40T 6 q40d6_2 := levelStep_fast (nl := 403) (nx := q40x5) (hExpand q40h6 6 9 64 512 [0x26ede3770720731c465111dfddffe0111c35c35dc9dcdde9df9c3511c35e03e046,0xe66ccdc83c346e58e6434418dd666ed5888f03f04e10cfc173f06e0f88,0x786bc1f86bc2386bc263c2bc2fc32390b77c3d7dd3bf07c5f71786f0f5deecfeea,0x77e118f0e92924b83f3e0fca32ca21258eebef8c42e0fe19,0x3c33dffe00942f0ff10dae1e5dd9bf0985dc3c42dbe65bbdecfb,0x1f018f0a884bc3e3886eefc45f0f25b5de5ddbbf0b8bbbf12e21,0x3e27e29b496fc552f16bb6f90f99bad7b5aef7dcfdfbbf02e21f0ce21e21,0xf86f87788710b6dbe67bbe0f8e0fca32ca386af1ddddf38e0f888,0x18bbbe1a8bbf120001400000000092,0x292492492bbbbbbbbbb9999aaaaa,0x22aaaaaaaaaaa92492492492bbb,0x37777777ad6b492495dddef7bdb6da,0x52492492495dddddddddef7bd8aa,0x8492bbbb4a32ca126db492492b,0xdddddc44436da495dddc4442492,0x157776db692492492577777692,0x292bbbb6db6db492592592492b,0x1caef2bbbbb88887cd0d8628578bd78c78cf102e1e,0x2bc6a2eed5abbbb8cb286db7cd37776db,0xb6dbbbbb8e0f8888f1be1af1ce1abcaef2bbbbbf1d,0x1b8888be20bdf8c6f1e377e3de3fe417be1ebb3fc6778f1cf2192,0x253119659467c1f0928f1a8c250a238663c8a12,0x578fa8f233efc91a5776ef886eef77771e3af9a9b,0xf90790f91c50aaaaaaaaaaaaaaaa492492,0xa4925a7a65e4ac89eb5ad0000a000,0x4000000049249249249b6db,0x5b6e66652142924924923fc98fbe1eb,0xf93f11259e596692491b336668831badcc7ac92,0x392492492cf83e238678433e19ccf3e3ca216f879794b,0x15e55a7c43e4db8f28f2b7c34fc95b6eee232cb2e1a8e0fe1ab,0x71e4fc3587c356f86a222386aeee2efcac6aaabcb00e1e,0x297106f6aed632cb1c89ad6bb8bc7bcb71bdf9763cbf1892,0x19239722a58cb2cf0b111e5a961783f9870ce178fa58,0x158f31d799799ed2def5be46d6b5be23ddeefc37c83cc71e698f35,0x71864cb91cec708e2233c62eef1e5de5f8c783f9b70d6318,0xe318c79a63cd400050000000000092,0xa49249249b6db6db9999aaaaa,0x1155555555555492492492496b5a,0xe8bcdc888b5ad69ebce179cdf9d70fab5e771e798d79eaf3e,0x1e1e4adebcfefd0388fd0612142bae7b5d2492492,0x295f0ff0f5fa167e87971265967e73e7fe89c49c35c35d75db0f869932e1af37,0x786b86b86b1c358c6318cf86bd0e338e1a8f3af40f44be1abe11e1a492,0x2966766760ecf19e79e6924924b24b258f3b,0x1f41c67e87c33c33e8b9e386719d6b89f42f5e8de8fdd479fc3de91e338f49b,0x13cf3c50adada3cf3cf3f87ad2bcf2cb33cff4ae259,0x1229cf2cb185df1107a49617847a5f0c9f8491fe99a,0x1d6f67eeecfd247e37c47e9b8]) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_3 : List (List Nat) := maskRows q40W [0,1,2,3,4,6] [183199,181791,181789,181903,6807,9815,9883,3487,3483,9935,1339919,3183,10031,10095,6895,687,10159,5231,943,911,6959,2927,5295,7023,2415,1839,431,6255,5343,516751,3551,113419,4239,84823,1111,85591,1879,432927,85791,781727,84767,1055,84239,84235,7063]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_3 : LevelN true q40T 6 q40d6_3 := levelStep_fast (nl := 403) (nx := q40x5) (hExpand q40h6 6 9 64 512 [0x367f0f2b5e90bd3b88fd3f1c3cad59faf505e8fbdefd455ab,0xad6b7b3eecff52f53f544bd577be48e6be8aeacf0ef21f4ce23f56e23f57e23e23,0x1644f18ce233ef9bbf4ae1ae14e49e6cf08f58c70d70d6318f4df4ef56f51,0x1f57a1555555555555555492492492,0x292def7b2f592222def7b0001400000,0x40000092492492496f7bdb6db,0x5ef7bda49257777bdef6db692492,0x1492495dddddddddef7bd8a1496b5a,0x3ad6d2492dddefd6b1eb79632cb0924925b,0x1def7eb98f5dc6318c6b5ad24925bdeb7bdeb5a,0x3a492def7bc7af6318c2492492496f7b,0x7692496b5ad6b5ad6f7bdac92c92492,0x14963d6f18c637bdef7bdede0bd64b0de3853188,0x188c67eb78c5dde3d73d7718e1a38ec70d70d631c358c63189,0x3325245312699f5ff6099c7b0ce7333cb269ec0999,0x2637b16739c96644533339f0ce4b25994160b32,0x6664b24b298934fb1ce266739e199931b867322,0x333332451ec845ecbecc471624a73cc8b32ce673,0x7d9e4a48d99b3cf9b6222233e19c7b467888ce233f03f04,0x73f69cfdabdafdb0dc3268929288ce2238663843866325928,0xc623db6248a633e0f8e0fe0f888f6e8c1b9ba2223388,0x7dbe7864bdc0b8667dc62324b2cf3c7b970ce0dc326f67e19e19cf38,0x633f03f048ce3dcf867dd3867867864deebeedc326f778ca38678672f03f04e0fe19f78,0x7867de4dc95c326e5ae6f3745c475718dd826edaefff0088f22e19f30e19f4be19f7a8,0x7dee24a4b33b19e0fe11c447be6318c67ee79e318f62e19e19,0x1e19ec2edb9292c63da78673c678c638678672592f7d8e198cf39,0x48a718c6319c47bf67c339e79f386319fba633cf1382f7f,0x12c4fc06386724b2c623e0631f05f078c1e71d8c63dab86718,0x73c60f3ce92923b1118e19cf1e13ef5847ac1f8e1588,0x6318837389a24a4a23dae3c2a2338f8488e198f85f0f8f86,0x150a311111c2b13f0e5f105f133f159f0cf0ce7df1f1692f8cf8d,0x1f8ec622392f9cba33abfb0fb7223db3c2fc33dbfdefc43c8fcc7d331118982f8f,0x944fc84470cfc8c467f25091f111831d11111118,0x22a86f7c3c91f695e32cb07ebb84fdecfc6f7f278,0xb39b6dbc70d7c9e3c2631e9b196518be15bb8b88b,0x378b1429b6f9ceed5da5c3fc3cbe523e1328cb28,0xddf9c7a47c345dddb6dbe746db6dbbbbb8f0a,0x311118f3af4ec5dddc4445c5df0adb6dbe75bb,0x1bb6db6dbbbbbc79e7a7e23e122222eeeef2,0xdde571110d8f95f96f97f98d69b3888ef99d6b4f5a,0x75e27e49af52f873b4debe68ef9b38eaf9caaaaaaaaaaaa,0x355555555e22df94eb5ad17c4111169e997ceb2,0x24f5ad6b4ebe7be7fe83e874db34c99fd136df8a3f32,0x1f53f89369b6cdf46d8000fa4000000000,0x406dbd79efa86a7e2a6665b6db6db9999,0x5699fddbf2bf3df4bdeff4df2df3ff4ab881ebc57d53e2f77bbfa78fa8e1ed3,0x3e7fe4d1f53f2ff40beabeafe63e8577bfd53d6ef77e2deabf19f583eb450a,0x3f5d5c9dcf1defc3db4b6aed679659f7979579f7a3fc6f107c77107107d7f103,0xfcd3f9d6dbef9e1ae1afaf8cb28c5ddbe79776dbf0b8f12,0xddf95f9a7ab45c462eeeed9df3673fa3fa6fa8fabface158ca32,0x1c5ddbe4f399dcf4e1999dd8af1dbbf61e1911f63f658f35f40f51,0x3eaf8c4470ac453aaaaaaaaaaaaaaaabbbb,0x1def7b2f8f2222bbbbbbbbbbbbdef7b]) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6_4 : List (List Nat) := maskRows q40W [0,2,1,3,7] [774503,1109359,5135,351,1135,3615,5183,3647]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l6_4 : LevelN true q40T 6 q40d6_4 := levelStep_fast (nl := 403) (nx := q40x5) (hExpand q40h6 6 9 64 512 [0x10001a000000000bbbbdef7b9f9099,0x666eeef77777777bdef618a15aa7abb,0x2aed6d2d9f1f259465945def67c5ddeeedb,0x5b7abbbb6dbdef7bbbbb8f928888def7b,0x1bcaef2bbbbbddef7bdb2646e7c3441a2338,0x738e10c7d9e7888888ce2338ce23ec222222383e32,0xc446511106318c6e7d8888318c6888888f36e1a,0x3eb1c351111f630f32fb42337119c707e71c1f8fb5cf06e1a,0x39c444447d918e64cb1c35f6d8ce31188e1588888,0x31888c3ccbedc8cde7c359fdc62311888373f1a338,0x31188888e15]) q40cfg q40l5 q40n5 rfl (by decide +kernel)
def q40d6 := ((q40d6_0 ++ q40d6_1) ++ (q40d6_2 ++ (q40d6_3 ++ q40d6_4)))
theorem q40l6 : LevelN true q40T 6 q40d6 := (LevelN_append (LevelN_append q40l6_0 q40l6_1) (LevelN_append q40l6_2 (LevelN_append q40l6_3 q40l6_4)))
def q40x6 := toC16 q40d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40n6 : 188 = q40d6.length := by
  simp only [q40d6,List.length_append,q40d6_0,q40d6_1,q40d6_2,q40d6_3,q40d6_4,wireMaskSize,wireBankSize] <;> rfl
def q40h7 : Array Nat := #[20879,8607,50080,70561,62370,86947,53927,683,74541,45871,12735,1049039,29151,25315,33511,17007,4607]
def q40d7_0 : List (List Nat) := maskRows q40W [0,2,1,4,3] [415,399,2943,4415,319,303,767,2975,863,3007,3039,607,3071,671,383,4447,1087,1311,511,831,447]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_0 : LevelN true q40T 7 q40d7_0 := levelStep_fast (nl := 188) (nx := q40x6) (hExpand q40h7 7 8 128 256 [0x3fffcffdfff7ffe13427fff10a3fea,0x1eaf8fefffc29855ffdffeffe15ffe167,0x3fe3ff8dbb73616dc42eb8c5ddddddddd,0x7718c6214c2a813f7ef85f0c3c31865f1f10ceed86961ad,0x605436b881561bec38d8150e77102b60563102bfbf9249,0x604f3cf3cf3cffedb6db6db6d,0x130e892c9209392495e1d9512a5139d,0x1ceaf0f370bee718cffe057e7fefffbff,0x61effc7ffa95d5fe21f7ffff7ffff,0x1ffffedb6db6db6ddddddddddd,0x718c6093ff24b24c3f24e492092a,0x9515ff8530a89fef8804f8824fc93f24f,0x15c9eb9310aedcdcd5e21dc2f73b9d5e226e17,0xee718cc29855028c453118e4e4ae5788f6245cd893604c4a,0x6af026e625c4ccc0989abaf02604e57cc09ffffeffe277,0x1e7ff13ffe3feaeaf8ffff103f7ff,0x3ff8a1fffffd6f731462967114f18c635eec54,0x17baf75e318c7d3c9fdfe4927e9,0x3c9fa792db662a9249b9ce72bc56c617,0x15ffedb6db6d9049c924af15ca89,0x54a2738c67ffffbff8b1f9fff8b316bf,0x7f116fffd4aeaff1173fffc41ffffdf,0x7ffe2effffc36de62f45fce2306318c36dc61,0x16db6de318c12493493bff24e9,0x24824a8a8efd3c9fc9fdf27e9,0xf3ceb7b9ce72bc62c6175f5ebdd7baf38,0xe33ffffdffc63ffbffefe7feaea,0xfc7fffcffbfffc7fffffeeee8,0x40188c98c630001bbbbba001e159e4f,0xc503c9fc7e4927ae79319776330cc67c8,0x3931a0924d5e34e30bae33b98d40c6b2492d7,0x18d9b85f7fe3032572a2a27ffffbff,0x39ffbffefe7feaeaf8ffff9fff,0xfdffffc7fffc6eee8ce46236e318c0,0x7746eeeee8c0c124934931b8925c6f,0x924c708e3ff249528a895e397858793c9,0x3e2e9fc9fc73cc73dd400474002f1d7185d7,0x8004760bc77dc2fa001be3c1df1e4ec33b621447,0x75bdd8cbb1cf53b039b76d8f423dc7c8fb1fa3f8452011481,0x52a4a2529122b5b76c82b20ea2909528ac85721a43c88,0x5a644b4a268929456db6b6ddf645537d,0x4d917bbbbbbbb6bb6db6db6db6d,0x1b5d6db6db6ed1232db646c8eb6d4c8f,0x1aab54ab5294a5f6597db456d6dc90,0x2db0db6a535369923bb6ec486dbdddd,0x1dddd6edb5c92b24ea64a54a6b6dc956db,0x5b694a537da64b536f92f6db515b64c5,0x368b6d52aaad821266db6dd6f76336a0d,0x29d81d6db6bb6db6db503934d326da6083,0x14094c101c11c1cc34b739ce739000ce739,0x20210030c49cb6801414169056495b40,0x45ab49dab2d40024f05a4facb2cb0005b6d,0x3628e62f646633e4474beca0a6fa6ca182795b36d,0x6da2db6db6db6894528c59496db5c14,0x194ab2d0520a54342c16b60a4a6aab54ab653fc9c9,0x507004a88fc81ca9682555b50a1594b2902185b0d6dcc49,0x18a598bf919c882795b320ec93a05b68432aeac868,0x32b256cae95e10cb059642842c16]) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7_1 : List (List Nat) := maskRows q40W [3,0,2,1,4] [3103,239,1215,927,223,3135,271]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l7_1 : LevelN true q40T 7 q40d7_1 := levelStep_fast (nl := 188) (nx := q40x6) (hExpand q40h7 7 8 128 256 [0x6fb4cb1a6df2cadb6dae59db6cb496b68,0x36daa5555ab4b6b6db739ce40c80339,0x39cdb6db6da2db6d0005a5bacb2cb0,0x1004b89732ea5dc2e86d6c4389514e2b4608c519234c6d8eaa52a5e48197b2fa5fcc0,0x660cc298731242592964ed957662cc698f32361be77391c11c1,0x1d6f40c80373b90051324590ada0000,0x19581698a94acb008db600505059b00369,0xcca69598006eeeec4b7adb63743ecb,0x7b3bbbae4336d89452b43996eb6ea6632529,0x14b61b6db6da66636db68d8484b69,0x666b536a537bf3338ccfc9d9a1e68cd28fd34ecd4b3566b0,0x2036d1a34a92a468f61c677313362a371874663568,0x18edb9dcc87910dc9593424f4a395d2bc2398e94a346036d8,0xa66ba39b0d28da3090b3ed99b2cb7e6d36eb,0x35cdb6db61b6d4a6a6d3373777772db,0x16001bbbadb6000999094a52db6d8,0x16db6c00361cc3cd88913753b03b5bdd8d9b1de6ec81,0x294cde9bf225b93727e52cb096ea52a702670a665399935e6c3]) q40cfg q40l6 q40n6 rfl (by decide +kernel)
def q40d7 := (q40d7_0 ++ q40d7_1)
theorem q40l7 : LevelN true q40T 7 q40d7 := (LevelN_append q40l7_0 q40l7_1)
def q40x7 := toC16 q40d7
theorem q40n7 : 28 = q40d7.length := rfl
def q40h8 : Array Nat := #[20529,19522,20035,39,65567]
def q40d8 : List (List Nat) := [[w4,w0,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q40l8 : LevelN true q40T 8 q40d8 := levelStep_fast (nl := 28) (nx := q40x7) (hExpand q40h8 4 7 16 128 [0x2462a6aaaeb2b6babec2c6cacd56d2d6dadee2e6eaedbc5,0x56f6faff01c15555]) q40cfg q40l7 q40n7 rfl (by decide +kernel)
theorem q40L : LowN true q40R q40T 9 := lowSearch q40B q40l8 (by decide +kernel)

def q41T : Nat := 5728525946440961272
def q41R : List Nat := [0,1,2,3,4,5]
def q41E : List (Nat × Nat × Nat) := [(0,3,2),(1,3,1),(2,4,0),(3,4,12),(4,6,22),(5,32,0)]
theorem q41B : baseOK q41T q41R q41E = true := by decide +kernel
theorem q41s0 : SliceProp true q41R q41T (18764712120593,3,[2,3,5],false) := mkSlice (w := 0) q41B q0B q0L (by decide +kernel)
theorem q41s1 : SliceProp true q41R q41T (1229764173535182848,3,[2,3,5],false) := mkSlice (w := 16) q41B q0B q0L (by decide +kernel)
theorem q41s2 : SliceProp true q41R q41T (1347420160,3,[1,3],true) := mkSlice (w := 20) q41B q1B q1L (by decide +kernel)
theorem q41s3 : SliceProp true q41R q41T (5787125522518507520,4,[1,3,5],true) := mkSlice (w := 20) q41B q2B q2L (by decide +kernel)
theorem q41s4 : SliceProp true q41R q41T (1347440720,4,[1,3,4],true) := mkSlice (w := 4) q41B q3B q3L (by decide +kernel)
theorem q41s5 : SliceProp true q41R q41T (5787213827046133840,5,[1,3,4,5],true) := mkSlice (w := 4) q41B q4B q4L (by decide +kernel)
theorem q41s6 : SliceProp true q41R q41T (21845,3,[1,2,3],false) := mkSlice (w := 0) q41B q5B q5L (by decide +kernel)
theorem q41s7 : SliceProp true q41R q41T (93823560602965,5,[1,2,3,5],false) := mkSlice (w := 0) q41B q6B q6L (by decide +kernel)
theorem q41s8 : SliceProp true q41R q41T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) q41B q7B q7L (by decide +kernel)
theorem q41s9 : SliceProp true q41R q41T (6148820867675914240,6,[1,2,3,5],false) := mkSlice (w := 16) q41B q8B q8L (by decide +kernel)
theorem q41s10 : SliceProp true q41R q41T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) q41B q10B q10L (by decide +kernel)
theorem q41s11 : SliceProp true q41R q41T (37529424241186,3,[2,3,5],false) := mkSlice (w := 1) q41B q0B q0L (by decide +kernel)
theorem q41s12 : SliceProp true q41R q41T (2459528347070365696,3,[2,3,5],false) := mkSlice (w := 17) q41B q0B q0L (by decide +kernel)
theorem q41s13 : SliceProp true q41R q41T (2694881440,3,[1,3,4],true) := mkSlice (w := 5) q41B q11B q11L (by decide +kernel)
theorem q41s14 : SliceProp true q41R q41T (11574427651397386240,3,[1,3,4],true) := mkSlice (w := 37) q41B q11B q11L (by decide +kernel)
theorem q41s15 : SliceProp true q41R q41T (11141120,3,[1,2],false) := mkSlice (w := 17) q41B q1B q1L (by decide +kernel)
theorem q41s16 : SliceProp true q41R q41T (47850746051952640,4,[1,2,5],false) := mkSlice (w := 17) q41B q12B q12L (by decide +kernel)
theorem q41s17 : SliceProp true q41R q41T (11141290,4,[1,2,4],false) := mkSlice (w := 1) q41B q13B q13L (by decide +kernel)
theorem q41s18 : SliceProp true q41R q41T (47851476196393130,5,[1,2,4,5],false) := mkSlice (w := 1) q41B q14B q14L (by decide +kernel)
theorem q41s19 : SliceProp true q41R q41T (12249977906276641280,4,[1,2,4,5],false) := mkSlice (w := 9) q41B q15B q15L (by decide +kernel)
theorem q41s20 : SliceProp true q41R q41T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) q41B q17B q17L (by decide +kernel)
theorem q41s21 : SliceProp true q41R q41T (12297829382473034410,7,[1,2,3,4,5],false) := mkSlice (w := 1) q41B q20B q20L (by decide +kernel)
theorem q41s22 : SliceProp true q41R q41T (57420895262343168,3,[0,2,5],false) := mkSlice (w := 18) q41B q0B q0L (by decide +kernel)
theorem q41s23 : SliceProp true q41R q41T (13369548,3,[0,2,4],false) := mkSlice (w := 2) q41B q21B q21L (by decide +kernel)
theorem q41s24 : SliceProp true q41R q41T (57421771435671756,5,[0,2,4,5],false) := mkSlice (w := 2) q41B q22B q22L (by decide +kernel)
theorem q41s25 : SliceProp true q41R q41T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) q41B q0B q0L (by decide +kernel)
theorem q41s26 : SliceProp true q41R q41T (14757170082422194176,4,[0,2,3,5],false) := mkSlice (w := 18) q41B q23B q23L (by decide +kernel)
theorem q41s27 : SliceProp true q41R q41T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) q41B q24B q24L (by decide +kernel)
theorem q41s28 : SliceProp true q41R q41T (14757395258967641292,6,[0,2,3,4,5],false) := mkSlice (w := 2) q41B q25B q25L (by decide +kernel)
theorem q41s29 : SliceProp true q41R q41T (17361376563513262080,3,[0,1,3],true) := mkSlice (w := 52) q41B q26B q26L (by decide +kernel)
theorem q41s30 : SliceProp true q41R q41T (17361376567555522560,5,[0,1,3,5],true) := mkSlice (w := 20) q41B q28B q28L (by decide +kernel)
theorem q41s31 : SliceProp true q41R q41T (71776119077928960,6,[0,1,2,5],false) := mkSlice (w := 16) q41B q30B q30L (by decide +kernel)
theorem q41s32 : SliceProp true q41R q41T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) q41B q31B q31L (by decide +kernel)
theorem q41s33 : SliceProp true q41R q41T (71777214294589695,7,[0,1,2,4,5],false) := mkSlice (w := 0) q41B q32B q32L (by decide +kernel)
theorem q41s34 : SliceProp true q41R q41T (18374686483949813760,4,[0,1,2,5],false) := mkSlice (w := 24) q41B q33B q33L (by decide +kernel)
theorem q41s35 : SliceProp true q41R q41T (18374966859414961920,5,[0,1,2,4,5],false) := mkSlice (w := 8) q41B q34B q34L (by decide +kernel)
theorem q41s36 : SliceProp true q41R q41T (65535,4,[0,1,2,3],false) := mkSlice (w := 0) q41B q35B q35L (by decide +kernel)
theorem q41s37 : SliceProp true q41R q41T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) q41B q36B q36L (by decide +kernel)
theorem q41s38 : SliceProp true q41R q41T (18446462598732840960,4,[0,1,2,3],true) := mkSlice (w := 48) q41B q37B q37L (by decide +kernel)
theorem q41s39 : SliceProp true q41R q41T (18446462603027742720,9,[0,1,2,3,5],false) := mkSlice (w := 16) q41B q38B q38L (by decide +kernel)
theorem q41s40 : SliceProp true q41R q41T (4294967295,9,[0,1,2,3,4],false) := mkSlice (w := 0) q41B q40B q40L (by decide +kernel)
def q41Z : List SliceD := [(18764712120593,3,[2,3,5],false),(1229764173535182848,3,[2,3,5],false),(1347420160,3,[1,3],true),(5787125522518507520,4,[1,3,5],true),(1347440720,4,[1,3,4],true),(5787213827046133840,5,[1,3,4,5],true),(21845,3,[1,2,3],false),(93823560602965,5,[1,2,3,5],false),(1431633920,4,[1,2,3],false),(6148820867675914240,6,[1,2,3,5],false),(6148914691236517205,7,[1,2,3,4,5],false),(37529424241186,3,[2,3,5],false),(2459528347070365696,3,[2,3,5],false),(2694881440,3,[1,3,4],true),(11574427651397386240,3,[1,3,4],true),(11141120,3,[1,2],false),(47850746051952640,4,[1,2,5],false),(11141290,4,[1,2,4],false),(47851476196393130,5,[1,2,4,5],false),(12249977906276641280,4,[1,2,4,5],false),(2863311530,5,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4,5],false),(57420895262343168,3,[0,2,5],false),(13369548,3,[0,2,4],false),(57421771435671756,5,[0,2,4,5],false),(3435921408,3,[0,2,3],false),(14757170082422194176,4,[0,2,3,5],false),(3435973836,5,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4,5],false),(17361376563513262080,3,[0,1,3],true),(17361376567555522560,5,[0,1,3,5],true),(71776119077928960,6,[0,1,2,5],false),(16711935,5,[0,1,2,4],false),(71777214294589695,7,[0,1,2,4,5],false),(18374686483949813760,4,[0,1,2,5],false),(18374966859414961920,5,[0,1,2,4,5],false),(65535,4,[0,1,2,3],false),(4294901760,7,[0,1,2,3],false),(18446462598732840960,4,[0,1,2,3],true),(18446462603027742720,9,[0,1,2,3,5],false),(4294967295,9,[0,1,2,3,4],false)]
theorem q41Zok : ∀ a ∈ q41Z, SliceProp true q41R q41T a := (sliceCons q41s0 (sliceCons q41s1 (sliceCons q41s2 (sliceCons q41s3 (sliceCons q41s4 (sliceCons q41s5 (sliceCons q41s6 (sliceCons q41s7 (sliceCons q41s8 (sliceCons q41s9 (sliceCons q41s10 (sliceCons q41s11 (sliceCons q41s12 (sliceCons q41s13 (sliceCons q41s14 (sliceCons q41s15 (sliceCons q41s16 (sliceCons q41s17 (sliceCons q41s18 (sliceCons q41s19 (sliceCons q41s20 (sliceCons q41s21 (sliceCons q41s22 (sliceCons q41s23 (sliceCons q41s24 (sliceCons q41s25 (sliceCons q41s26 (sliceCons q41s27 (sliceCons q41s28 (sliceCons q41s29 (sliceCons q41s30 (sliceCons q41s31 (sliceCons q41s32 (sliceCons q41s33 (sliceCons q41s34 (sliceCons q41s35 (sliceCons q41s36 (sliceCons q41s37 (sliceCons q41s38 (sliceCons q41s39 (sliceCons q41s40 sliceEnd)))))))))))))))))))))))))))))))))))))))))
def q41C : List (Nat × List (Nat × Nat × Nat)) := [(39,[]),(40,[]),(10,[]),(21,[]),(33,[]),(9,[]),(40,[(0,0,1)]),(5,[]),(39,[(3,0,1)]),(39,[(0,0,1)]),(28,[]),(18,[]),(24,[]),(39,[(1,0,1)]),(20,[]),(27,[]),(40,[(1,0,1)]),(40,[(2,0,1)]),(40,[(3,0,1)]),(40,[(0,0,2)]),(39,[(1,0,2)]),(40,[(1,0,2)]),(40,[(2,0,2)]),(39,[(3,0,2)]),(40,[(3,0,2)]),(40,[(0,0,3)]),(39,[(1,0,3)]),(40,[(1,0,3)]),(40,[(2,0,3)]),(31,[]),(40,[(3,0,3)]),(39,[(0,1,2)]),(40,[(0,1,2)]),(39,[(2,1,2)]),(39,[(3,1,2)]),(30,[]),(3,[]),(4,[]),(39,[(1,1,2)]),(40,[(1,1,2)]),(40,[(2,1,2)]),(40,[(3,1,2)]),(32,[]),(17,[]),(39,[(2,1,3)]),(40,[(0,1,3)]),(39,[(1,1,3)]),(40,[(1,1,3)]),(40,[(2,1,3)]),(40,[(3,1,3)]),(37,[]),(40,[(0,1,4)]),(40,[(0,2,3)]),(39,[(2,2,3)]),(39,[(1,2,3)]),(40,[(1,2,3)]),(40,[(2,2,3)]),(40,[(3,2,3)]),(40,[(0,2,4)]),(40,[(0,0,1),(1,5,3)]),(35,[]),(21,[(1,0,2)]),(40,[(0,0,1),(3,5,3)]),(21,[(1,0,4)]),(40,[(0,0,1),(3,0,1)]),(40,[(3,0,1),(0,0,1)]),(0,[]),(11,[]),(40,[(1,0,3),(0,0,1)]),(40,[(0,0,1),(3,0,3)]),(7,[]),(16,[]),(10,[(1,0,2)]),(9,[(1,0,2)]),(40,[(2,1,3),(0,0,1)]),(1,[]),(10,[(3,0,2)]),(40,[(0,1,4),(0,0,1)]),(40,[(0,0,1),(0,1,4)]),(39,[(3,0,1),(0,1,2)]),(40,[(0,0,1),(0,1,2)]),(39,[(0,0,1),(0,1,2)]),(40,[(0,1,2),(0,0,1)]),(39,[(2,1,2),(3,0,1)]),(39,[(3,1,2),(0,0,1)]),(40,[(0,0,1),(0,1,3)]),(31,[(0,0,1)]),(39,[(0,0,1),(1,1,3)]),(39,[(2,1,3),(0,0,1)]),(40,[(0,0,1),(0,2,3)]),(39,[(2,2,3),(0,0,1)]),(39,[(3,0,1),(1,2,3)]),(40,[(2,2,3),(0,0,1)]),(40,[(0,0,1),(2,2,3)]),(39,[(2,2,3),(3,0,1)]),(40,[(0,0,1),(0,2,4)]),(26,[]),(39,[(1,0,1),(0,5,2)]),(13,[]),(40,[(1,0,1),(0,5,2)]),(40,[(1,0,1),(0,5,4)]),(19,[]),(21,[(0,1,3)]),(28,[(0,1,3)]),(40,[(1,0,1),(0,2,4)]),(40,[(2,0,1),(1,5,3)]),(40,[(2,0,1),(3,5,4)]),(39,[(3,0,1),(1,5,2)]),(40,[(3,0,1),(3,5,2)]),(39,[(3,0,1),(3,5,2)]),(40,[(0,0,2),(3,0,1)]),(40,[(3,0,1),(0,0,2)]),(40,[(3,0,1),(2,0,2)]),(14,[]),(40,[(0,1,2),(3,0,1)]),(21,[(3,0,1)]),(39,[(3,1,2),(3,0,1)]),(21,[(0,0,3)]),(40,[(0,1,4),(3,0,1)]),(40,[(3,0,1),(0,1,4)]),(21,[(2,1,2)]),(40,[(0,2,4),(3,0,1)]),(37,[(3,0,1)]),(40,[(3,0,1),(0,2,4)]),(40,[(3,0,1),(1,5,2)]),(40,[(3,0,1),(0,1,2)]),(39,[(0,1,2),(3,0,1)]),(39,[(3,0,1),(1,1,2)]),(39,[(3,0,1),(2,1,2)]),(40,[(3,0,1),(2,1,2)]),(40,[(2,1,2),(3,0,1)]),(39,[(3,0,1),(3,1,2)]),(39,[(3,0,1),(1,1,3)]),(39,[(2,1,3),(3,0,1)]),(40,[(2,1,3),(3,0,1)]),(39,[(1,2,3),(3,0,1)]),(40,[(3,0,1),(1,2,3)]),(40,[(1,2,3),(3,0,1)]),(39,[(3,0,1),(2,2,3)]),(40,[(2,2,3),(3,0,1)]),(40,[(3,0,1),(2,2,3)]),(40,[(0,0,2),(3,5,1)]),(40,[(0,0,2),(1,5,3)]),(40,[(1,0,3),(0,0,2)]),(9,[(3,0,1)]),(40,[(1,1,3),(0,0,2)]),(40,[(0,0,2),(1,1,3)]),(40,[(2,1,3),(0,0,2)]),(40,[(0,1,4),(0,0,2)]),(40,[(0,0,2),(0,1,4)]),(39,[(1,0,2),(0,5,1)]),(40,[(1,0,2),(0,5,1)]),(39,[(1,0,2),(2,5,1)]),(40,[(0,1,4),(1,0,2)]),(40,[(1,0,2),(0,1,4)]),(40,[(1,0,2),(0,5,4)]),(40,[(2,0,2),(3,5,1)]),(40,[(2,0,2),(1,5,3)]),(40,[(2,0,2),(3,5,3)]),(40,[(2,0,2),(3,5,4)]),(40,[(1,1,3),(2,0,2)]),(40,[(2,0,2),(1,1,3)]),(40,[(2,1,3),(2,0,2)]),(40,[(0,1,4),(2,0,2)]),(40,[(2,0,2),(0,1,4)]),(40,[(0,1,4),(3,0,2)]),(40,[(3,0,2),(0,1,4)]),(40,[(0,0,3),(3,5,1)]),(40,[(0,1,4),(0,0,3)]),(8,[]),(2,[]),(12,[]),(40,[(1,0,3),(0,1,2)]),(39,[(3,1,2),(1,0,3)]),(40,[(1,0,3),(3,1,2)]),(39,[(1,0,3),(1,1,3)]),(40,[(1,0,3),(1,1,3)]),(27,[(1,0,2)]),(39,[(1,0,3),(0,5,1)]),(40,[(1,0,3),(0,5,1)]),(39,[(1,0,3),(2,5,1)]),(40,[(0,1,4),(1,0,3)]),(40,[(1,0,3),(0,1,4)]),(34,[]),(39,[(2,2,3),(1,0,3)]),(40,[(1,0,3),(2,2,3)]),(39,[(1,0,3),(0,5,2)]),(40,[(1,0,3),(0,5,2)]),(40,[(1,0,3),(0,2,4)]),(40,[(0,1,4),(2,0,3)]),(15,[]),(40,[(3,0,3),(3,5,1)]),(40,[(3,0,3),(3,5,2)]),(40,[(3,0,3),(3,5,4)]),(40,[(0,1,2),(3,0,3)]),(40,[(1,1,3),(3,0,3)]),(40,[(3,0,3),(1,1,3)]),(40,[(0,1,4),(3,0,3)]),(22,[]),(40,[(3,0,3),(0,1,4)]),(40,[(2,2,3),(3,0,3)]),(40,[(0,2,4),(3,0,3)]),(24,[(0,1,2)]),(40,[(0,1,2),(2,5,0)]),(39,[(3,1,2),(0,1,2)]),(39,[(2,2,3),(0,5,1)]),(40,[(0,1,2),(0,5,3)]),(39,[(0,1,2),(1,5,3)]),(40,[(0,1,2),(1,5,3)]),(39,[(1,2,3),(0,5,1)]),(39,[(1,1,3),(0,5,2)]),(40,[(0,1,2),(2,5,3)]),(40,[(2,2,3),(0,5,1)]),(39,[(2,2,3),(3,5,1)]),(40,[(0,1,2),(3,5,3)]),(31,[(0,1,2)]),(40,[(0,1,2),(0,5,4)]),(37,[(0,1,2)]),(40,[(0,2,4),(0,5,1)]),(39,[(0,1,2),(1,1,2)]),(40,[(0,1,3),(0,1,2)]),(40,[(0,1,2),(0,1,3)]),(39,[(0,1,2),(1,1,3)]),(40,[(2,1,3),(0,1,2)]),(40,[(0,1,2),(0,1,4)]),(40,[(0,1,4),(0,1,2)]),(40,[(0,2,3),(0,1,2)]),(40,[(0,1,2),(0,2,3)]),(39,[(2,2,3),(0,1,2)]),(40,[(0,1,2),(2,2,3)]),(40,[(2,2,3),(0,1,2)]),(40,[(0,1,2),(0,2,4)]),(40,[(0,2,4),(0,1,2)]),(40,[(1,1,2),(0,5,0)]),(39,[(1,1,2),(2,5,0)]),(39,[(1,1,2),(2,5,3)]),(40,[(1,1,2),(2,5,3)]),(40,[(1,1,2),(0,5,4)]),(39,[(2,1,2),(1,5,3)]),(40,[(2,1,2),(1,5,3)]),(40,[(2,1,2),(3,5,4)]),(39,[(2,1,2),(3,1,2)]),(40,[(0,1,3),(2,1,2)]),(39,[(2,1,2),(1,1,3)]),(40,[(2,1,3),(2,1,2)]),(31,[(2,1,2)]),(40,[(0,1,4),(2,1,2)]),(40,[(2,1,2),(0,1,4)]),(39,[(3,1,2),(1,5,0)]),(40,[(3,1,2),(1,5,0)]),(40,[(3,1,2),(3,5,0)]),(39,[(3,1,2),(3,5,0)]),(39,[(3,1,2),(1,5,3)]),(40,[(3,1,2),(1,5,3)]),(39,[(2,2,3),(2,5,1)]),(40,[(3,1,2),(3,5,4)]),(37,[(3,1,2)]),(39,[(3,1,2),(1,5,4)]),(39,[(2,2,3),(3,1,2)]),(39,[(3,1,2),(2,2,3)]),(40,[(3,1,2),(2,2,3)]),(40,[(2,2,3),(3,1,2)]),(27,[(0,1,3)]),(40,[(0,2,4),(3,1,2)]),(40,[(3,1,2),(0,2,4)]),(40,[(0,1,3),(3,5,2)]),(40,[(0,1,4),(0,1,3)]),(40,[(0,1,3),(0,1,4)]),(40,[(2,2,3),(0,1,3)]),(39,[(2,1,3),(2,2,3)]),(40,[(0,2,4),(0,1,3)]),(40,[(0,1,3),(0,2,4)]),(39,[(1,1,3),(0,5,0)]),(40,[(1,1,3),(0,5,0)]),(39,[(1,1,3),(2,5,0)]),(40,[(1,1,3),(2,5,0)]),(39,[(2,1,3),(1,1,3)]),(40,[(1,2,3),(1,1,3)]),(40,[(1,1,3),(2,2,3)]),(40,[(1,1,3),(0,5,2)]),(39,[(1,1,3),(2,5,2)]),(40,[(0,2,4),(1,1,3)]),(40,[(1,1,3),(0,2,4)]),(40,[(1,1,3),(0,5,4)]),(40,[(2,1,3),(0,5,0)]),(40,[(2,1,3),(0,5,2)]),(40,[(2,1,3),(2,5,2)]),(39,[(2,1,3),(3,5,2)]),(23,[]),(40,[(2,1,3),(3,5,2)]),(40,[(2,1,3),(0,1,4)]),(40,[(2,1,3),(0,2,3)]),(40,[(1,2,3),(2,1,3)]),(40,[(2,1,3),(2,2,3)]),(40,[(2,2,3),(2,1,3)]),(40,[(0,2,4),(2,1,3)]),(40,[(2,1,3),(0,2,4)]),(40,[(3,1,3),(1,5,0)]),(40,[(3,1,3),(3,5,2)]),(40,[(3,1,3),(3,5,4)]),(40,[(0,2,4),(3,1,3)]),(40,[(3,1,3),(0,2,4)]),(40,[(0,1,4),(0,5,0)]),(40,[(0,1,4),(1,5,0)]),(40,[(0,1,4),(3,5,0)]),(40,[(0,1,4),(2,5,0)]),(40,[(0,1,4),(0,5,2)]),(25,[]),(40,[(0,1,4),(1,5,2)]),(40,[(0,1,4),(2,5,2)]),(40,[(0,1,4),(3,5,2)]),(40,[(0,1,4),(0,5,3)]),(40,[(0,1,4),(1,5,3)]),(40,[(0,1,4),(2,5,3)]),(40,[(0,1,4),(3,5,3)]),(40,[(0,1,4),(0,2,3)]),(40,[(0,1,4),(1,2,3)]),(40,[(1,2,3),(0,1,4)]),(37,[(2,2,3)]),(40,[(2,2,3),(0,1,4)]),(40,[(0,1,4),(2,2,3)]),(40,[(0,1,4),(3,2,3)]),(40,[(0,2,3),(3,5,1)]),(40,[(0,2,3),(0,2,4)]),(40,[(0,2,4),(0,2,3)]),(40,[(1,2,3),(0,5,1)]),(39,[(1,2,3),(2,5,1)]),(40,[(1,2,3),(0,5,4)]),(39,[(2,2,3),(1,5,1)]),(40,[(2,2,3),(1,5,1)]),(40,[(2,2,3),(2,5,1)]),(40,[(2,2,3),(3,5,1)]),(40,[(2,2,3),(0,2,4)]),(40,[(0,2,4),(2,2,3)]),(40,[(3,2,3),(1,5,0)]),(40,[(3,2,3),(3,5,0)]),(40,[(3,2,3),(3,5,1)]),(40,[(3,2,3),(3,5,4)]),(40,[(0,2,4),(3,5,1)]),(40,[(0,2,4),(2,5,1)]),(40,[(0,2,4),(0,5,3)]),(40,[(0,2,4),(2,5,3)]),(21,[(1,0,2),(0,5,1)]),(24,[(1,0,3)]),(7,[(3,0,2)]),(9,[(3,0,2)]),(31,[(0,0,1),(0,1,2)]),(21,[(1,1,4)]),(38,[]),(21,[(0,0,3),(3,5,1)]),(21,[(2,1,2),(0,0,3)]),(9,[(3,0,1),(1,4,3)]),(21,[(2,1,2),(1,5,0)]),(36,[]),(37,[(2,2,3),(0,1,2)]),(29,[]),(37,[(2,1,3),(2,2,3)]),(7,[(1,1,3)]),(37,[(2,2,3),(3,4,1)]),(21,[(0,0,3),(1,1,4)]),(21,[(1,0,2),(1,1,4)]),(21,[(0,0,3),(2,1,2)]),(21,[(1,1,4),(2,5,0)]),(37,[(0,1,2),(2,2,3)]),(6,[])]
def q41t : Tabs := (q41C.map (mkCut true q41Z),[],[[]],[3,4,5,6,7,10,11,14,15,19,20,21,26,27,30,32,33,34,35,36,37,38,39,40,41,42,43,46,47,48,49,50,51,52,53,54,56,57,58,59,62],[0,1,2,8,9,12,13,16,17,18,22,23,24,25,28,29,31,44,45,55,60,61,63])
theorem q41tp : TabsP true q41R q41T q41t := mkTabsP (cutsGood q41Zok (by decide +kernel)) (by decide +kernel)
def q41PM : List Nat := [8,16,32,64,128,1024,2048,16384,32768,524288,1048576,2097152,67108864,134217728,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,4611686018427387904]
def q41QM : List Nat := [1,2,4,256,512,4096,8192,65536,131072,262144,4194304,8388608,16777216,33554432,268435456,536870912,2147483648,17592186044416,35184372088832,36028797018963968,1152921504606846976,2305843009213693952,9223372036854775808]
def q41C16 := toC16 q41t.cuts
def q41K16 := toC16 (q41t.kws.map mkKwM)
theorem q41cfg : DagCfg true q41R q41T q41E q41t 365 365 8388607 41 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092,144115205255727104,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) q41PM q41QM q41C16 q41K16 := mkDagCfg q41B q41tp (by decide +kernel)
def q41P : List (List Nat) := [[7,5,12,10,66,29,36,70,35,11,2,37,3,15,4,96],[71,67,170,60,14,0,198,103,113,43,101,50,98,202,1,190],[42,307,215,349,75,117,72,357,183,169,31,8,102,34,262,86],[76,343,344,115,61,245,120,73,144,345,177,256,350,207,210,342],[359,6,116,32,217,355,18,353,56,208,213,205,53,248,59,79],[228,310,257,33,46,171,122,204,48,318,351,63,94,331,366,434],[44,288,365,371,381,384,385,390,9,411,109,269,352,367,373,378],[386,406,417,433,435,438,599,38,83,254,347,368,369,370,376,387],[389,391,395,413,416,418,441,511,26,108,293,372,380,383,392,394],[400,402,403,415,431,432,440,454,676,54,715,212,218,279,375,377],[388,393,398,407,408,410,414,419,429,430,437,439,442,457,458,461],[19,476,20,506,509,510,561,562,590,598,714,721,726,91,832,840],[878,1321,216,235,319,374,379,382,396,399,13,412,436,445,452,456],[459,460,473,495,22,496,497,504,23,529,559,577,580,582,584,595],[596,613,41,679,687,700,712,740,901,157,258,1844,328,358,397,401],[404,409,424,428,443,444,450,451,453,455,462,468,469,470,471,474],[479,481,486,490,491,494,500,502,507,514,519]]
def q41W : Array Nat := #[w1,w0,w3,w2,w4,w5,w6,w9,w7,w8,w10,w11,w12,w13,w14,w15,w16,w17,w19,w20,w21,w24,w22,w18,w27,w29,w23,w32,w26,w30,w28,w25,w31,w35,w37,w33,w34,w36,w40,w42,w41,w39,w38,w43,w49,w50,w52,w44,w54,w45,w48,w58,w46,w55,w56,w60,w47,w57,w61,w59,w67,w63,w62,w53,w65,w70,w75,w68,w76,w77,w51,w73,w72,w71,w81,w87,w90,w85,w86,w91,w64,w80,w89,w74,w84,w94,w88,w79,w92,w98,w78,w93,w83,w95,w97,w103,w104,w99,w96,w108,w100,w112,w101,w102,w111,w115,w117,w69,w107,w113,w110,w106,w122,w105,w129,w130,w131,w116,w125,w118,w135,w126,w121,w119,w140,w141,w142,w143,w144,w137,w109,w133,w150,w147,w123,w138,w82,w154,w148,w139,w134,w127,w128,w155,w156,w163,w146,w164,w149,w153,w165,w166,w167,w168,w158,w66,w152,w114,w173,w162,w174,w120,w179,w180,w181,w157,w161,w182,w183,w184,w175,w169,w136,w171,w189,w190,w159,w172,w191,w192,w193,w194,w195,w196,w197,w198,w199,w200,w201,w202,w203,w145,w176,w215,w187,w185,w177,w132,w216,w217,w218,w219,w220,w221,w222,w223,w205,w204,w234,w206,w235,w208,w236,w209,w237,w238,w239,w240,w241,w242,w243,w244,w214,w245,w246,w247,w248,w249,w151,w226,w227,w186,w224,w207,w270,w271,w272,w230,w273,w274,w211,w275,w231,w232,w276,w212,w277,w278,w279,w280,w281,w282,w283,w284,w285,w286,w287,w288,w289,w290,w312,w313,w314,w250,w315,w316,w254,w255,w256,w257,w267,w229,w317,w318,w258,w259,w319,w261,w262,w263,w264,w178,w265,w210,w320,w213,w321,w322,w266,w323,w324,w325,w326,w327,w328,w329,w330,w331,w332,w333,w334,w335,w336,w337,w349,w293,w350,w351,w352,w353,w251,w252,w253,w225,w228,w354,w295,w355,w296,w356,w357,w358,w359,w260,w360,w299,w361,w362,w363,w302,w364,w365,w366,w367,w368,w303,w369,w304,w370,w306,w188,w371,w372,w373,w374,w375,w376,w377,w378,w379,w380,w268,w381,w382,w383,w384,w385,w386,w269,w387,w388,w311,w389,w390,w391,13474975696904305408,w338,14902075604643794638,18397485201154441040,17207390840222969548,w292,14766965554206919918,17364456273855836410,17316604797659443280,15982393049595305420,17510262536618963712,w294,14973571339666640844,18084954904991541930,5787125522518507520,1996519168,7378697629483820646,1145324612,8391460049216894068,1157690018086580464,17506054705618485248,15046526358548119552,2518113565017252594,17506092235042726434,18443647801720373236,4679311413463761136,5711777382218878788,18446744073389534444,18017488184300730890,4251462920413657856,14846905667382070794,18414373957459050380,18081952508102574080,18228597638108347640,3467824627879784480,17362783942439403520,w298,w300,18392981532806545216,w339,9982791526344425472,4991395763172212736,3233857728,18226067696211984384,3732415143318664140,18080539541171272426,732409065076558378,5782710158698238016,17577549349719638016,9268549459969605792,17577605424812667648,17940354033390252272,w341,w342,18394107157835742976,2315026818062655648,w343,w344,13527330841448594362,14758014507352522752,3602876266761420,14721365912184474700,w160,14739380585576057996,4923635421337109588,12302333050820930234,5495601301519879236,5497994422938029260,6076556857492915268,w305,18216159773593488588,w345,14754016683072998400,12658210811234942890,3528624150576378104,14481545572659022072,14954430749188083592,5764695485306654720,4643282066680594544,8070573679429316608,13310388701792567296,13328606475597691128,17637491167447020740,3689348814691381296,71777214289412272,2964369584,13310582971753345200,13513256293745867520,3472544642320364788,18446475848706886668,18446744073456844800,4288741280,14612491944359231488,18446744072783186120,18446744072715814084,14770962356284227584,14250796599201824768,17709279638850895872,14747262005184875688,14978690889145057280,w307,w346,w308,w309,4557361348983324672,w347,3729037392057742272,1134924423669747648,18175679535020571708,18446744073705422592,4290838272,w310,4326899365240912908,13455066839855529984,18413810406210076416,18374966859424006026,17722790437736153088,12288645574160943626,18446744073452712112,31526228191084784,4287168256,18446744073706209024,4291624704,68680925125542128,18424507486119722992,49540626704761072,2964386032,12302333325698837242,12288821496021428746,821096688,18446744073444323568,w348,18446744072849771712,918748342970748096,13838646915996893196,12275311040733555290,12681855078651330560,10376012068900765696,8102099355985510512,17361376565676474368,18446744072375808128,8608621853779489008,14757395258954271744,9838263505985767672,14757170082472722432,18446744072513695920,6872316419297266764,4919281870686178508,18446744073449566208,4932792875729865980,18446744069426118896,9851849569870597372,9996314394087787258,18427322278837157882,9187343236349358320,14974415502548978824,15914838024376868060,18445899635894321148,38281180957114504,17365019232399323388,10342674360942759816,16348879061405328098,18438018216285503456,63051356870541536,18378907569219370766,17433715636587003904,17213020425657839328,17153909778591706638,1013009672410427118,68117983761924338,58547688522645712,18154287110368066544,17650807902529930308,17072020291429597184,21392424652505164,12898506148373639936,3684000708578784032,1280068684,17050888365133589664,56295854348697800,14829509151453675520,289581452671372492,14901848220485156864,15914595186925895680,15914683491453522000,16195191379033383104,17207128280282169344,4665800408420073664,14465782733441386688,16915778314696714944,18206079296368868520,17555862178641408930,13893816853258617040,14761955157027389440,3684788551609941930,886096747448503372,13890439101997695172,13898320521606512864,14766740231632584704,13891565019084669128,17364191317323284480,15042252281972052160,15982149181352181760,14177547959176053952,17721664537829048320,5479838462302243852,6704836252929907980,17721757996317431040,9151454082924314368,16927342153366634496,9271364252687040682,18445618178097414144,23644258826453076,18433232179607633664,18446744072547383994,2324335242,18446744073695985456,2350914877601620128,w340,12288071586141437952,1084241610541891584,18445883091680293104,17363893315312349432,17325612134355234928,18446744069423497352,17362767398225375476,17364754267276836864,3029279922503428618,17506330657267317498,18445899584354713584,1157513409031327824,18226332609794863344,6144129251559101696,17365019180859715824,17307598285597372656,17577830755976937456,13892478953765732352,18215934597048041472,214699212,9847270842674219176,12288822045777242762,10126498280243760264,14973342864586309632,17072245467975044300,14902110926454845166,14178532589018825796,18377782339327164330,12153113714985830536,70932570320928972,17510051430386381568,9982979173465631402,3688504170768249600,14770906057852898508,11577066524949217450,14973624116224786380,13892479829939060940,17926851858799327432,18426759045415763896,18446744069419040836,2000975684,18446744072560884616,18374966859419418436,8608480567723325184,281200098869184,794897463403612936,18446744069583014410,18446744073524278516,4109694196,18443366378283204608,269328809260276,18377782708694351872,14757395257687572608,18446462601697165312,18154010102157279232,32651595522244724,18446744069616697344,18446744073708568560,18424506455327571712,18446744072378908672,13524515292816915200,5711970896265412420,5208492444341520456,18446744070694653004,18180183203368467532,14952178915014135680,18446744072845577344,18446744073384553632,71777214293344492,18374966859419942732,3689348814740665120,14757395259286413260,736912733424454202,14349700487641850,18070968386938534400,4542512487396425482,14918964360948403978,14192249804032376832,1166697217343418608,3616666410319674096,18446744072644247680,18446744073653517480,18422537230001766400,17349256393181688004,281251638476748,12297829381900372104,71777214286790792,3706519050318263152,3468036627465564400,18206066067869593760,4037079200,14973922350163955466,17338858569413427200,14757395258761330816,3689348814690332704,3473103219997208826,3511383816838770938,2319618722218701040,8084226246595113200,3544603318706828784,9277415234543288320,18446744072114708720,2700124400,15042110719849943040,14177406397053944832,6704977815052017100,7668058320836127338,18446744070492536896,18446744070471565056,18446744070471614208,18446528831423462460,18391855615719571260,16888756304609340,13903456477860003840,17564038550834380800,4340397124605456432,4543075394400304896,881593079100607548,14969965164864995328,13310666861054590204,18446744073693626124,4279041804,18446744069616700428,17564305732159992576,14974415773995368448,18427322003959250874,71777214290067642,18378908608601456640,18374966859427545024,13310441684509143088,18446744069961949344,18446462602976428032,12297829381925669386,14745010171010927776,14767303181586137088,13513331936709902284,17564319802472857548,18446744072107368576,18080263658241916928,18386788988828188458,17714064713456091136,18446744073453760704,4039176384,6867144785070456780,18432968356949655552,18446744071572586656,15417228902962364416,18446744072651587824,3237003504,13722935909990640,13513106760164455168,4543062200260768512,12943401407169442560,69806825032646896,1996553984,13310653615375446256,17908827805199167488,68118018121662714,18446744070559891456,13524591090399772656,4968597320845492464,4543286500632887040,18446744070270287616,18162155284297740288,16515312,18446744073693626112,4279041792,18446744069953593504,9838334149600528584,18446744069684088912,13450838848278559402,9991810450861984426,18446744072887471872,2324302346,3233808384,18446744070235681008,18446744073658233072,18446744073453760512,4039176192,18446744072651538672,3236954352,214695936,9838676381184688138,2464219937417374458,18396359833823281100,18430136246920871748,4340569318434327756,5495742039008267332,5694888625914269448,6148914691147059200,9838113388289261568,9838263506791086328,18408462891888987136,18446744071573635248,17651577268611776512,9838122218734225416,71777214293868788,14757178912874956808,9851774511022115000,18432388630845652864,4919131753000748276,14757170082740985600,6872316419292810248,3689348814738699010,4182430125797341706,736913558058175226,723401729189280506,17723342344503477444,14974415777225031808,17361376773713952816,17347918545228410880,18446744073703980970,3472553455593258232,18446744073653514400,6148820867675914240,14978919445571879040,14757170082473771008,4327111296107216076,18429574104421171200,14770694333145025596,18446744072513663024,13889326430589865164,18432388630799514816,3678596248149753804,6515119223774796394,18446744072513712368,18446744073584308224,14757170083277897472,17361641479259291888,18413248315249983432,18446744071705249992,14974203846362923008,17361641480060465392,1085102592486935050,3472540229418285818,18374966859424005898,14974203846602002176,795464819993612042,14716638716558573808,14716863068470299900,12297829382478277370,12297641735441285120,9838113388406702080,3708701061153878256,4575657217921970416,14974203845284986880,12731729132257292336]
def q41d3 : List (List Nat) := maskRows q41W [7,19,364] [31,3467811,28008809,189847550640]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l3 : LevelN true q41T 3 q41d3 := levelStep_fast (nl := 0) (nx := []) [] q41cfg (LevelN_nil true q41T 2) rfl rfl (by decide +kernel)
def q41x3 := toC16 q41d3
theorem q41n3 : 4 = q41d3.length := rfl
def q41d4_0 : List (List Nat) := maskRows q41W [1,0,7,2,18,3,4,19,6,22] [114844522499,50268,355849230339,585512540163,65818,20676082578433,29869336,125477083139,8529101836,10273820,356558067715,586221377539,357684310049,179390388227,359390800930,82988526850,47975461,110094881,54797,45270537,8200737,157637153,372237,326436385,34972,10396,204956,102556,22708,71860,25576588,218126497,436398117,40940866,49244,21345350,159364418,43472946,364826,847986,374090,80988,146524,34953266,373838]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l4_0 : LevelN true q41T 4 q41d4_0 := levelStep_fast (nl := 4) (nx := q41x3) [170,365,366,367,367,367,66,365] q41cfg q41l3 q41n3 rfl (by decide +kernel)
def q41d4_1 : List (List Nat) := maskRows q41W [1,0,3,40,21,2,89,16,55] [2837746182,77569697,219385506,30237,293815252485,152943778,220237474,2997664,55047429,55057669,18316549,221533445,2360855372320,265315,78923,97875,81384981,81788437,87070,74269,87130,48730,74329,16414,40734250,2907841064]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l4_1 : LevelN true q41T 4 q41d4_1 := levelStep_fast (nl := 4) (nx := q41x3) [366,351,198,198,368,368,368] q41cfg q41l3 q41n3 rfl (by decide +kernel)
def q41d4 := (q41d4_0 ++ q41d4_1)
theorem q41l4 : LevelN true q41T 4 q41d4 := (LevelN_append q41l4_0 q41l4_1)
def q41x4 := toC16 q41d4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n4 : 71 = q41d4.length := by
  simp only [q41d4,List.length_append,q41d4_0,q41d4_1,wireMaskSize,wireBankSize] <;> rfl
def q41h5 : Array Nat := #[524335,71825,352434,202931,67703,174203,37021,365758,98495]
def q41d5_0 : List (List Nat) := maskRows q41W [0,1,14,2,4,5,3,7,6,48,27,85] [470397209,262565939,99274989642,99308867626,99400880170,119459939,119353673,961462287,442926,664079,573186063,292903,160307,102557,730,2387,901167,3166255,78544935,94479,259043343,37007,38951,64856117,61526069,184883,262590515,77981,78617,262484249,172175,90263,670,2327,2056719,1816615,3172391,95555,34174050,38083,111825,34190609,103633,85615889,173251]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_0 : LevelN true q41T 5 q41d5_0 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x368194470956d0ad6d90170af9204855b96e8dee5b96f0ad6f0957024090,0x1b6421e8]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_1 : List (List Nat) := maskRows q41W [1,0,2,5,34,3,11,6,14,63] [5675224099,260203,41187,5678389346,162022,9894,8565835,6835302,8539334,19983,6876261,18055,77027,7224706055,136332807,4300299,4288134,117611595,117599430,88614112293,106663975,53881080869,64917543,65641547,65629382,21312796,40219,21789,9388309,49437,26006,21310741,255261,46363,19862,16237597,340253,166183965,50581,41834777,17732038712,23031986,17920057,7810871345,378302507]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_1 : LevelN true q41T 5 q41d5_1 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x3bd66b8ae2b8cac4744ba251572a0655cd725cd73958,0x18e]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_2 : List (List Nat) := maskRows q41W [0,1,14,2,5,11,48,3,6] [12425115794,8875391361,7384318064770,12457907850,12437034634,145361935,101470,90703,32891407,75451407,71655951,38808599,228895,129559,20083,3421741,14185,176159,53253647,3420717,4330,33039,44451,151575,4341775,68190223,32862,52915735,52831773,8107061,7690805,107797015,23155,32823859,3417645,10089,32810793,247863,3494415,3419175,4206,44327,257615,189606935,151639]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_2 : LevelN true q41T 5 q41d5_2 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x18974480511c255d02b5d00b8a158576d12d755d64bac2e215856906,0x84a12819572b35d80c5cd765c52088dee5d9205dc2b5dc25]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_3 : List (List Nat) := maskRows q41W [0,1,11,3,5,27,2,26,9,7,6,75] [839314923539,218867232835,55353,685,1445,1409083,426029099,426401843,901179,47147,419891,102957,85615653,692779,1061391,2641518635,1718771770,1722179630,45076557,57797,44462357,1520660507,1036567,218263575,37646599,1032744983,2644668443,479885,480645,965,324805,263365,542021,1242309,398983315,276578389,3182871,3186719,68447371283,2072607,2637,2074651,3192907,576992267,191533642]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_3 : LevelN true q41T 5 q41d5_3 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x578a12c8be8d1bcbcaf2bd2f4652f6be7d715f17c9ef7bb97d]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_4 : List (List Nat) := maskRows q41W [1,3,0,4,7,2,6,22,39,8] [144247831,664557575,431960071,10256438,10743862,99745863,521319,7099117668,360803389447,83070353415,66497579,36657227,36657179,45185132,45259884,45325357,34021,45327,260175,411,116107,14607,17897739,56591,287,522511,115983,80043,227483,22731,22683,71835,85163,132267,17106995,48663,17186867,17062419,17111571,80971364,34357,31545875,31595027,91701,119319]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_4 : LevelN true q41T 5 q41d5_4 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0xef65f77f6da7f4cf64cf65ed335f362415f57d7ec486]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_5 : List (List Nat) := maskRows q41W [1,8,2,0,3,52,42,7,22,6,39,112] [173891611,19132953,139812891,368783,44327205,469,813,2389,250149,57391,180271,75862,338055183,405551,259567645,319575,90707,175,90323,286931,676039,231,1859631,340055,528471,123438,422446,3199503,2151,3203119,2668388397,684079,827949,2095,270741,732718091,181275,76054,1040923,1427,3347,58395,259023897,71590931,226331]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_5 : LevelN true q41T 5 q41d5_5 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0xe4cf2be48755fd7fb580eee603b8620972ff97f603980e]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_6 : List (List Nat) := maskRows q41W [3,0,1,8,2,7,22,37,39,6] [303,311567,667949326,522511,399,115983,79965,147573,227437,23117,189557,22637,71789,85085,132189,31899,90321947,55392283,84123,11950095,55572507,143190449159,77979,21659,193691,20457626,263199,59547,523791,372254,157636623,371774,157636615,32827,804375,61673134117,61673183269,3569840658,42567777287,38324124679,35830823,4416551,3569794563,4213881863,4917372179126288]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_6 : LevelN true q41T 5 q41d5_6 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x2c0f304c1b04c25ecc1307ffedb7ffbdb602c71]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_7 : List (List Nat) := maskRows q41W [3,1,7,19,2,4,0,16] [4254,6558,167626307,4957,4893,3368477272,1776142168,8862,2718,51358,25758,65567,5775,18063,32543,1498840,54583,82231,13359,7741,11933223,11945511,11966759,64124967,8951311,8963599,66079,77343,91695,39471,4733455,4738575,39641103,131127,97557091,31742563,31743601,21092963,17896999,17909287,17915957,21099619,21094001,21152819,26485]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_7 : LevelN true q41T 5 q41d5_7 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x1eea25da315b68c431512d856195dac3b10c4b156db6d,0x1ac2b0cc2b1611b0dcc3b17cc42bac67318c4b14c5c98bf6f6f6d98d,0x3cc6fb75]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_8 : List (List Nat) := maskRows q41W [4,0,2,1,3,7,32,6] [21947015,2156423,8813,13515,7879,10676166,20247238,12790862,9378379,6859,26471,29085006,20269254,24423,20310919,47734663,10862,5739,201927,98408987,35901,61245,47502875,7894073,7888437,47502905,47515193,6565697080,6565709368,202045,7972409,202301,7920185,202557,202813,8866861446,5494786827,2484986375,1775080199,2487324935,3001115,24110615,1776151559,9390875,18875454560786]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_8 : LevelN true q41T 5 q41d5_8 := levelStep_fast (nl := 71) (nx := q41x4) [66,344,70,170,357,344,357,170] q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_9 : List (List Nat) := maskRows q41W [4,0,18,2,3,7,1,6,44] [3551860237,337808467,23467603,8949059,8954473,7781032521,338666059,7572300361,6194559629377,20450627,24719,20456041,13187,12847,408095,70799,57235,47439961,47342107,311,17799,5511,148671811,79662403,371,5571,93342,26174,21829150,4286094,115255,4375175,124559,51343,11415,29743,89135,21054,102447,51247,11319,35895,17455,5167,40591]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_9 : LevelN true q41T 5 q41d5_9 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x4712c4b16398e63f98f10e97d4be63ada21d10eb20c7d64297d6d,0xd640be64591b5902c40cac959b26ca565592acb32f598b365d8766596,0x1621986258a6698561996]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_10 : List (List Nat) := maskRows q41W [2,0,4,1,6,3,16,18,7,58] [146583,357527,224407,85159,191543,8660115,8711191,191639,205975,132263,310423,8650899,8831117,8635527,155117643,85249099,43473002,43531339,90065856523,43674699,364635,43481171,817214,23100,124409916,81229,146765,85238859,34953322,42793,31047,218126382,23340,124410156,72492,77102,77612,359212,85549,132937811,8994839,103970899,132653,109082707,680753235]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_10 : LevelN true q41T 5 q41d5_10 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x5976444758d9b64b33623b26ce665b997663ecee86758bfb18cee6799f681a1,0x405]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_11 : List (List Nat) := maskRows q41W [4,0,3,1,2,13,12,7] [20031050003,170395151,99060495,170625807,24087311,1580815,2249755,3097304974601,2250011,27349,6182597,24074823,6616107,55385913,13873175,1955918859,19854062603,2004688665,8343,2202682,8099525,16821,8738382,24073799,16853,34309573,205399,122423,93271,8951342,8963630,39471,17478699,55398969,2252090,2139947,6039825961,93239,14050071,205911,16492398361,11531435542,11559082503,1778277265,6189205]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_11 : LevelN true q41T 5 q41d5_11 := levelStep_fast (nl := 71) (nx := q41x4) [198,29,36,202,354] q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_12 : List (List Nat) := maskRows q41W [4,1,0,3,6,5,2,25,20,38] [90351694,90331151,20646615051,90351690,90331147,42567770126,16316581,12866466853,69482379428,0x9b7d2e6b424,37978247,47755403,525469,91287,824351,153755,57499,825501,74503,12039,248611,186147,826919,8528391,81431,8552981,310807,27398229,72627246,210219,47068175,46216490,38324286478,300856397,688465997,828526,61649163,51095124227,7856044291,411807758,155139147,6964299,75878423,25650261,526367]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_12 : LevelN true q41T 5 q41d5_12 := levelStep_fast (nl := 71) (nx := q41x4) (decHints q41P 17 [13988439592589289078,249570848453814]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_13 : List (List Nat) := maskRows q41W [3,1,0,4,7,2,41,6,21,55] [91254,91422,123626554,76351630,118871,829471,830607,25677965,691916815,692768907,52551,43608079,525583,43661575,527533,153883,25712809,528527,110060559,85547,31401,132651,529035,110061067,529581,69914766,372909,263271,263439,963,35011623,110114831,33165,423574585,42247,42311,92278,219849767,851,72275,833654,834647,156759,157267,308819]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_13 : LevelN true q41T 5 q41d5_13 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x1db266afe4cf339b7343cd179a36837ffb7a3d80524005,0xe2436f348d2e]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_14 : List (List Nat) := maskRows q41W [0,1,3,2,40,7,21,4,89] [109932590,128675886,17995791,17907757,18309135,78999,483,97991,105559,87213,87465,49065,74666,72987,4332571,116255,265247,78871,51483,371,23639,97879,97863,343,339,182867,5207,116311,98091,87101,74302,266011,87353,48953,74554,16445,418534,419046,419527,420067,104647,16613,420551,13667493,185005]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_14 : LevelN true q41T 5 q41d5_14 := levelStep_fast (nl := 71) (nx := q41x4) (hExpand q41h5 5 9 32 512 [0x3bdf57f7b5ad34b9a69ffed3ffed44da7015a8f657f3533,0xefb54d5cdacfb5bb353b69b5cd7b61a7b4fed880ad4920d65,0x19c35b36ca1aeb36cdb26be50d87366d8fb7b79b1]) q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5_15 : List (List Nat) := maskRows q41W [0,3,4,2,6,1,31,29,51,82] [56056985652,368947,369943,591,47944234,700551722,253079,513083,367759,842799,843807,157783,103135381,844955,368795,154717,8680537,132175,9455909,308423695,8018806828]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l5_15 : LevelN true q41T 5 q41d5_15 := levelStep_fast (nl := 71) (nx := q41x4) [198,36,36,36,415] q41cfg q41l4 q41n4 rfl (by decide +kernel)
def q41d5 := ((((q41d5_0 ++ q41d5_1) ++ (q41d5_2 ++ q41d5_3)) ++ ((q41d5_4 ++ q41d5_5) ++ (q41d5_6 ++ q41d5_7))) ++ (((q41d5_8 ++ q41d5_9) ++ (q41d5_10 ++ q41d5_11)) ++ ((q41d5_12 ++ q41d5_13) ++ (q41d5_14 ++ q41d5_15))))
theorem q41l5 : LevelN true q41T 5 q41d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l5_0 q41l5_1) (LevelN_append q41l5_2 q41l5_3)) (LevelN_append (LevelN_append q41l5_4 q41l5_5) (LevelN_append q41l5_6 q41l5_7))) (LevelN_append (LevelN_append (LevelN_append q41l5_8 q41l5_9) (LevelN_append q41l5_10 q41l5_11)) (LevelN_append (LevelN_append q41l5_12 q41l5_13) (LevelN_append q41l5_14 q41l5_15))))
def q41x5 := toC16 q41d5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n5 : 696 = q41d5.length := by
  simp only [q41d5,List.length_append,q41d5_0,q41d5_1,q41d5_2,q41d5_3,q41d5_4,q41d5_5,q41d5_6,q41d5_7,q41d5_8,q41d5_9,q41d5_10,q41d5_11,q41d5_12,q41d5_13,q41d5_14,q41d5_15,wireMaskSize,wireBankSize] <;> rfl
def q41h6 : Array Nat := #[3148927,1182975,6493471,71983,366911,168319,2332063,498095,2827697,11642291,3318199,7615,2298367,466439,10067471,956959,3709487,11280947,140853,7054903,2466363,5809725,11249215,1218143,235135,67112703,3219207,1416975,108305,11478803,1647383,11706143,399167,5576543,335719,11444079,3383159,1977208,8596345,4728699,5547901,6006655,2167743,1152991,6234087,6628331,11315181,11773935,2202623]
def q41d6_0 : List (List Nat) := maskRows q41W [2,1,0,3,4,5,34,14,66,10,6,8] [3343,2827,673807,85250361,1802303,111901,470396983,86331,66331,558956575,196923,1806399,103709,103195,85868575,566303,262516791,316447,270447,3151,2635,57999463,85266535,77935,70735,70219,159870,86139,66139,196731,103003,94383,202799,2703,205967,442535,663687,242159783,291463,572813479,1019967,85250229,233655,159926,92213303]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_0 : LevelN true q41T 6 q41d6_0 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1d8ee18aa4ce6e673555572ab19db3a96d8a96d,0xbafefe5fdfce93b7d919faf9e33f5f3eca5b696e5d8c,0xd2dfb0bce6aa4d2dfd294e6aae499493a5c3f49b6971,0x3fe23109a54b9752e7d0e5e9739ce7373fffdc4aaca59,0x18d52ddcde9707fd7f72de9717fd4bfe9a7889b6b128a076e,0x4b199cb199ca73492a5d0b933ce734bace7394f39,0xe739cbb92ed85555c2ef8739ce7394d3ce739,0xd2ec5b4e13a385b6977c334a975a5da97897712e5e73557,0x955a5df1093774e313eeca7c9e536278538d46b39a5e696ee,0x164e979]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_1 : List (List Nat) := maskRows q41W [0,1,4,14,2,5,6,3,48,18] [21567,9388063,24887,49215,25693,21310495,46255,733,8351,10335,471,47199,104663,172247,53295,88239,88487,88231,23611,77883,9307,9531,7679003,143139899,51291,255039,452671,26671,19005,113727,46143,46127,605,98877,823,79415,8223,351,78943,104543,172127,453947,88367,88111,6457076755]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_1 : LevelN true q41T 6 q41d6_1 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x524dd57f72926eb9ce77f9e6c33eccce63297af9f3f5,0x12ec8cffb39ce5d0697adb4bdfbfcae2697b5a5f317fce2afc,0xb17e65392794e49c93ce652a5e252a0065152f9a9492493,0x19d2fb4bf134bfcba741ea74c019b6ce733bd9c924a97d6d4d377,0x1ca79cd302d86d8f2aaaf53019caabd305d94e97da55a98392a9,0x1339f5302e493cc558f39e2ab9caa93fb13,0xa4ae9279cca59ccb54c267399493ea6129854d2ee493e,0x1eeffbfeeeffa985ec3dd4c3530fd1dd9eeeffb2ab9,0x39eeea623994c4d3149cba9569d30d4c4b6d30f4c55316555cd319a34c11,0x25c928e34c452f54c695cd31b4c4d31dbefd73d4c52fff3b3f12,0x34bace98fa64252a64252a60e52952f12d4a991a63b529318aac617,0xb955]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_2 : List (List Nat) := maskRows q41W [0,3,1,5,27,4,2,11,8,6] [6909029,23583,13595,18715,791,10527,11543,42614815,51735,31807,21312571,187439,58431,28211,8547389,21567,9388087,13735997,20457533,49215,26163,21310519,21403709,8247,10807,105015,256047,301118,325463111,394439,240847,151759,19636367,41103,24263,8543438,9439431,27019,21963,9388483,8647,8643,11203,161999,65871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_2 : LevelN true q41T 6 q41d6_2 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x14210555ca348250504f14928132658252,0x1e9d324674c9ce733bd9c924a7cd4f8ca539ce6d4da,0x16a034d408139aaaaf5324d34aaf4ca735cd7354c9aa9,0x1339ca4e6739495604dd5cf15569a5527f,0xfc4a04dd7f8c69a94a581a69a6a52eeeeeff9a55,0x169aeeea657bbe532d1532c940755fdcff29a501d5a69a,0x1a125aefb7cfb7cfff69a8ca65e998f9fa978cc34cc5332555cd335a,0x2699425c93ae34cad32fa2d7532cbfd331cd4b0ca52c32,0x70c7f5294b0cb0cb0ca51fd4512ab955615572c,0x1616124a7b36254cdc0c14bfe0940a57e040949a6b0e1a67352,0x196ca6029925a671adee21b69934e96f62ecd99ccb326a5275639,0x554ef5de98245329078b9a677409dea104924d33cc,0x1a67d73b129e16da67b652c18849d699f]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_3 : List (List Nat) := maskRows q41W [0,1,2,3,11,5,4,6,9,63] [182335,242751,110772255,243743,109727,17908791,40911927,113727,46143,46139,19613,19767,6833183,17815,60575,130207,17967,60734,18215,17959,50342971,76859,240365599,40307,6843485,28117,28263,25191,225391,64760911,6841437,6988879,6858783,6838363,719,232843371,167471,164175,164431,345375,17732078652,450623,57121851,23071901,117599287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_3 : LevelN true q41T 6 q41d6_3 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x38875754dcb0aa9258492c66c6313a5c1b6971e,0x6040ea5cbbbba040e8ff77747e9a0e8ece799d4b9e7b39,0x1cf72aecececeeea687b39a68a9a34e9a0a689d14d08a690d34b95,0x69a2a6929a669249d2a69e351a492a6a0d3474b0534a69609ce70204094a52,0x69a6d4a54ba2b29a9a5ba2a0a93db4caa3ba9aac4d32d9a5829a9a6aa74b06229564a2,0x6801587ffd76d2f54cbc64620bf83bbfa99ad177a62d14ccc17,0x1234358f1d3188a66a0d33b8f1ab8d8b4cfd34b4d54a3f2a0052a69db9,0x269a86d8cec1c9e793a6af99cc4669aca6ae9ac]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_4 : List (List Nat) := maskRows q41W [1,2,3,5,0,34,11,14,66,6,27,10] [512287,86351,67911,2547807,558956631,82354267,311583,196943,1806431,103254,104775,85868631,565847,262668319,262606927,262516827,262504539,315991,53423,110779,65723,98491,102587,695,200879,2215,53419,78011,798907,691,200875,2211,54317,111677,66621,99389,103485,1589,3109,85250158,159869,111222,512063,86127,67687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_4 : LevelN true q41T 6 q41d6_4 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0xeca6b69ae63d35ae5d69ae73b366c4e9afa6c18eeb18c14d7978c,0x69b02ecd8ca6b124a9b1a6cb66cd9d4d93d367c9d3692e4e74dace9b675,0x1cf4db674dbaba74d9d3714dce72f4dc52e739ce739b9ea6dba9b9e,0x3c4924aaca5294a492539ce7d4dd71727a9b3,0x1e3292734d3e9d3772ea6f29bde9e674df274dff39e2ab9,0x1caab97278d3794dc5380524a73eea6f69bfa700ce64d3832,0xca539ce6aaab39ce739ce65c927a9b6ea6e652,0xca4492493294a492539ce7c5c994ba9c2e,0x2652a5ca5d4e1f619d3893a715d7a74e34e9c757a70a9c8a725cf15,0x55a6955cb93c69c3a7237c6739cd5556739ce73,0x33997249ea717a9c994a5224924994a52a6ce9c2,0x6313ca74d8d3694b977669b2a5ce9c3ed94e5254dad388f4db53954e2b9]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_5 : List (List Nat) := maskRows q41W [0,1,2,11,14,5,3,6,48] [227439,14948455,14934126,10667725,8875382350,101431,90647,46903,32847415,38770199,38816823,71611959,15935,127599,10656317,29247,20031,20027,13981,14127,64055,8101949,10815,4694047,12591,24639,12957,10655263,23163,9949,4191,5279,463,23711,52431,86223,26683,32887,5486,4292663,32823,5438,44155,44395,44139]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_5 : LevelN true q41T 6 q41d6_5 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x2db4e36c4a9cb4a9b7a71de9b8a722329cb2f4dcd393199ca73492a730b933,0x39ca79cd39b39ce53ce739ce5dc976c2aaae177,0x1c39ce739ca69e739cd39c69cf384e8e1a7429d1c334a9cda73a9d2,0x329d39fdc4b979cd55cf31569d0953a2927349d53,0x292ba74d9c653a7dd8534fa9b44d3eec3dd869d4ece53ce69d5,0x1a6c7a3bb39cf72ae7ed9cf53ac194ebd3653a7569d74d24d24e9d8,0x5349349374d34d3ce69d9661c29a69f249d36aeb4db53b2e52,0x2db4dbbae7ed9a1273cd867da9b8ce7ed1e8ca76a3d1ea604bb29b98c8fe1,0x1ce739d8e8a75a9daa68453b669dccf2d3454edd3aeb4eeb549067b2b1ee,0x762c7934e524d396a52961a77b39949249d2a77f939cd2,0x14a9e02e4d3474b053b869e19ce74f0a54e961940945294a54eeea52]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_6 : List (List Nat) := maskRows q41W [0,11,1,5,2,14,27,3,6] [91199,127551,63549,319039,226367,13359,7677499,56895,23103,23087,10035,8142907,8118815,32810527,170047,319551,83091999,83106335,4151,25399,39735,52535,86327,189588029,32825918,20917295,44079,32833597,145362071,32397462551,3454487,16079,10656459,63693,93839,29391,23247,14275,4273743,64205,10959,4694215,6868047,320207,10228815]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_6 : LevelN true q41T 6 q41d6_6 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x539bae5257a6e924a73ca64d3c52cce9e3ce7339e739,0x669a72cca59ccb52953c99ce652a78fa9e4cd3cb4e9f761ee,0x1ea6efa3fddd4f353a9d4f2f77753cf4f4747673ddd4de6739ee,0x2ab9cf7753d3dd4f553d79c32ea5593a6f674f3d3d54d1b6d3d14f5a59a6fa9ec,0x651c9d37f3a58334f6955734f768d3044b92504f1a7a69da,0x69ef2b9a7029efa7aa9f0df53b99ea7ae9208f7663c9539b3a7c69f2953c294a9f2a7069f3,0x652a60e52953a52d4a52a7d29dea7c3529254f0d3eaac34e61a731588,0x284155728d20a105050493c52c3375a7da9c2,0x18c4929cc969a6a035369a9ce4d4a5294b4d351f69a,0x5a94bba0777775387dcd34aad35ddd4fbf747e9f8a6829f8,0x1492c34fce1c385e034d34d354fd7ca7ef0a5869c475a7169fa734fdd2412,0xb4d4da]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_7 : List (List Nat) := maskRows q41W [0,11,3,1,2,5,27,30,12,13] [77933,49263,641135,21306439,21310543,21403755,8271,8526927,6068303,642159,256047,535140461,301166,671,257183,119983,75959,10427,11423,62623,47291,114847,644255,350271,302143,258111,8479,8478,188959,26391,99095,28183,26135,10783,47647,23191607,40247,40231,8547635,78135,184631,21310743,24715294,105831471,380104765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_7 : LevelN true q41T 6 q41d6_7 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1492a7f29c6a1339dda814fb34d34d354fefda9fe8fa54e3538eead34d7d9a,0x3424b5df6f9f6a723edf669a8ca7fea008fd3fa5e9c98ca7fb0d4011ea804aab9,0x350168d3284b9249d71a7de9ffd16ba9f8a482a00e6a52c32,0x194a52d4b0c7f529540694a58655024a52d4a51fd540ba61,0x777d7d19baf14a7372bf5381df4ae66eaa49,0x900b90013c3bbb89e03b7d50301aee,0x7bbbbb89e4777776eeefaa81f7466e8cee8c8c8cfa,0xc66f206f3f5bbaa07de7b77269f7767bb39ecf766a08e,0x63a7503d4109e69f68c3b8824804020927853c51f,0x16a50226aa09]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_8 : List (List Nat) := maskRows q41W [0,11,1,2,3,5,26,9,10,38] [105831477,127261,52097053,26903,51996695,457791,351295,185407,48682039,137225275,58655,58654,46647,259127,679,791,248375,185911,5992539,99687507,8283,6023243,7371,6034523,68164699,65647,135343,83179,120039,687,165099,463,799,352319,128287,128285,61363231,188306463,21791,51991583,79903,294063,20512815,20480171,20567207]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_8 : LevelN true q41T 6 q41d6_8 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x169ac182a09c0d34d34d358302acfb04b71e999cfea72,0x4920cc955c13c1213945294a5296ed7d6e12,0x8900240484a5292053a78310ebd812c09740ee,0x1e55633bbbbbbeba040e8102040c1dd869d4c387a920e,0x70f761a82ba3aa0ba6c7394d34d3a682a0aa82339cd418d8c3858ceee,0xf777777d77318d8a833b29d41bcca83b9a6bb9a69aee,0x3dcaad35d507f77ca84108ee0108a6851dd4eb229f7a83c0,0x14211508f6433bb2339e19cd4242a13a6caa14c819cd3459,0x34fc54219cd40f508f23350ad34750b5417509d42f3a85279a85ea16a862a109d419503fd6c492,0x6a19814ec53f2ab4d6d3954ecb29faf8aac66edcce633e3143ee75,0x55c3aabb80e1dddd0279a582750d6cd93a869a]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_9 : List (List Nat) := maskRows q41W [0,3,1,11,2,6,7,5,9] [10229533,25997597,112799,38971,32380447,93755543,268408983,32380439,60088351,20452895,12891,86583,11311,86623,86615,11343,35919,59983,351,23647,40511,42527,37947,32831,16699,16443,62015,68159,60207,23869,116421775,22279311,151695,4712463,56682639,46470171,49873287,82207,49873031,68190239,176799,2218071,2218070,129927766,2293527]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_9 : LevelN true q41T 6 q41d6_9 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x19ee98d94bed3f892550dc0d9b0333f6ce73f668333f6ce632a1c,0x2d669afa72e9816c53fbbcaac636a750eb54beb6a6ca87956981eddbbb98c,0x3bcb6158ea000370000a8700088c8ca76914ffc1828,0x90aaef50fc125dddc0081a18c6346382063,0x468201777a7b51500c17350168921ddc022a207,0xd44304040006aa2200631aa67463c74f722a02820200,0x2001a1ad0d6b5ad6868040d6a0eaa23d6a09,0x2aae744e8c1249e3507c11512542306a2504542409,0xa952482494024e492a5766c272699f,0x1a772a2671b18b509eccf33b3dcabb3675449513aecea8995ae,0xd42196aa288fe1940c3865870cb0ca52c34ef4a54906a5293252,0x65294beb4c954532912492493df44a53a77e52,0x1948ca0409cea2a350b543551319ce73a782a2a529405f01e7,0x4000f87bc3c7c01008]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_10 : List (List Nat) := maskRows q41W [1,3,4,0,2,5,39,22,6] [92507543069,4031515,3542039,4032027,3542551,4033051,8967735,229439,59219999,18345503,3430167,3429911,4282135,27423,27421,22592573,22629949,43195,17083,17081,19355,4278963,48363,48539,22687,9327,120607,75887,130095,76063,63051295,108655,6887,463,78031,5351,31431,6767,8303,12399,367,335,77903,130671,229999]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_10 : LevelN true q41T 6 q41d6_10 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x19aab95505fc0107c3caae5541f38,0x41048f2ab955f6f1888d3b79b1fdb2a2b877870c,0x1a8b0bed3ef77aa2dd1da7def3fbdee8767545d5179c49,0x1c4fbdef7bd34ea2ea8c3d14aa2f4929c74db589249cc9c12,0x7a751899b6ce733bd9cb65463bd6dc3f33bdd951935bd812d54652,0x6050554cde1a8cf7f145b362d4678ac8b16062fc81f3ef8b51a7cf98b03060,0x1f983e7ca8d707cc18295fc183e60c129546da940a8de551c6b54ce7df5a,0x1a8daa39d7df5ad7c812fbc096aa3a]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_11 : List (List Nat) := maskRows q41W [1,3,0,2,4,6,22,8,5,65] [8560919,9412631,52011031,383426839,14431,189150547,21851,56415,354415,41023,461887,227447,107643,8315,8287,8283,36987,10363,70779,82043,8531035,89871,21039,17051151,14879,65055,52783,8735,179777039,39455,94383,15383943,13680007,48295,8568199,9419911,17186863,48303,6836367,6836363,134631695,101519,33967,9405583,15369613]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_11 : LevelN true q41T 6 q41d6_11 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x6582a36d6a5825aa8ef52c1a960c12fffa8db5bda00754ab37a8dcec,0x6a386aa3c6b7bb3eff76aa3ddeb1ea3e237b51ceb6ef5c96547f5201dbe,0xef77bb76ef76ef4bd46951ed4830e27ef8b52162b21c124b3521b3ffd99,0xd48618cfe6af0254263aaaaabd488aae555aa917d52241,0x13db5ea46a91f9c9a90faa45e7e77c44f0aaaabbb8e,0x19abc52]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_12 : List (List Nat) := maskRows q41W [1,0,3,2,8,6,4,7,5] [40485659,16955,4702747,4784667,7705119,31105055,4297247,71967,142879,323135,19103,19101,203807,48287,6037583,86062407,54539543,16195678,40031,21798959,213567,93247,45631,45627,59455,59447,26271,21754911,21829151,231535,11383,21151,11479,36055,73935,177311,232047,140399,42591,81007,67311183,4834847,4835351,8157189901,9819695]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_12 : LevelN true q41T 6 q41d6_12 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1a1215ea485555ea8c555ea49ea9215499cdcaaaab9,0x1559abc5234265092ea93aaaaaaab8fea4946f5ff7,0x1e7e773d52554964aab955deffb3ffcd45751e3b1a77,0x410eaaaaf5262aaabd49ab52717a9311526c1ecf35b2a4f,0x1c51aa8b2a3ea938635a940ef5dea514680a942a2da8fe99da91aa4ad5481aa91ea4b,0x1a9146f76363f5d87d5209d9b3d4cf326aae55666a525a94ea54]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_13 : List (List Nat) := maskRows q41W [1,2,8,3,0,42,6,5,52] [4271787,25996843,12187,12179,7231,7063,5622439,7079,22591,25994287,9623,7738911,50751,35867287,43415,39099,10927,229535,59219999,28223,53871,4207,4159,4143,232511,18543,5231,35439,41071,84599,199775,375,351,343,323679,324191,4265519,4331039,4331055,4770327,5919,5911,70358551,324639,71455]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_13 : LevelN true q41T 6 q41d6_13 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0xb6926a5533a19899cd93c128e9ce73654ad394db58db3,0x6734e64e0954a53a950ce73352b4e5b76fd54af39d4a552b933,0x1a948ed519a96369a967a714a73352c4529958a4768a96aa5b,0x6752d19cea5b3b189b6d4b8c2db375a9728497352ee5b5c3ed7,0x2ca978bad4a68a97ced2ceea982a61276d4a7cf53154c7b55153254cb9,0x7b35333553154b48c4a8c4e6a54a98ea5ba9936754cf5346249389a9509a95ea5f,0x1519a9a58c9cfe899cd939325399339d4ae4ce73,0xd4b466c9ce667264a735555]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_14 : List (List Nat) := maskRows q41W [1,0,8,3,5,2,39,22,52] [26007333,71463,325415,15671,53047,325943,103731,3895,78119,130871,31527,34011,5571769,12387513,10257587,3015851,4719787,110263,107103,22703,9311,25994413,3102255,81083,75871,130079,63049263,63051311,108639,6877,3791,78031,5341,31437,6751,8287,12383,3679,3663,77903,130655,326239,229983,5215,5727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_14 : LevelN true q41T 6 q41d6_14 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x926a6a3325939cd93a95a739cc9a96cce73249,0x1a9ae739ce73a9b2a67a9b4c52a9a1b4ce64a69d4dc4931273,0x713537124e24924938924d4de664cd939ce6c,0xcea56c3f18c666a709b27538ca3aa71c2d54e4d6d97ca9ca5b59539ce2,0x1c094f0b30e1a66ea74f9145b16a746a296fbe40f8d54ebf1a8183e60,0xe0f9f2a76c1f3060c14affcc183060c153bfca9e2a79c153d7cf9f7a673e7ca9dea7b,0x1f9f7f953e6b5afbd4fb8652f953f7c]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_15 : List (List Nat) := maskRows q41W [3,8,1,2,0,22,6,13,5,12] [9412631,52011031,383426839,543596823,191,148269,228135,78141,225567,21807,56383,147581,41055,461919,227447,107631,8303,8255,8239,36975,10351,70767,82031,8530991,38975,67743,53741599,6883359,150282962973,32442399,654367,333130783,31903,213875743,9403423,52001823,114719,39451,8735,8719,188575,70299,98971,147615,39067]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_15 : LevelN true q41T 6 q41d6_15 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x652a9dea7ff983e60f95407cc183e4a583060c1d53bef3b59d03e6c6d,0x29d4f0d4d94ab25140a5592a9e5953d35540b55417dfef541ed63d508f529d4f706a85,0x3b76bb19543550fb6a53deef6a70db5416d7ea9d6a83aa233d89fbb5544b4c660,0x3f1849353febaa7061676e339b955aa299f5f5545395,0x7e9ddcb824924f71aa2b95f87001c0,0x1039f8701dbe1545d51834e4b92e6a8d7]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_16 : List (List Nat) := maskRows q41W [8,1,0,2,3,10,5] [853791,853787,1501471,1528991,1495583,1066783,1499807,8521503,1496863,6923997,8413,13231454,23511,15279,11951,9930063,6508175,9429919,6720543,11327,6507551,42271,1073055,3089439,3089435,81999,21515607,3447,3383,6499607,4049181,24891,52383,7359,7355,1070023,5047,1081935,1068463,9791,7670431,9247,23538335,2751,6498975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_16 : LevelN true q41T 6 q41d6_16 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x27aa8ede4801c0e77771546a37741aa30ce66a8f9e0,0x19cd6a9093583060aa41a6b034d3526b0609cf71339b272,0x2c94e7b899924199339cf04e6e5577770,0x1e7e04004e7396d9ce7327399cc4a5bb70,0x100002202528a23b89e3f5bb76a73e2673,0x19ce6e555559ddc9a79ca69a794d3ce62661c2c,0x1e633bb98c63229c5dcab548d524a1dddcbb87,0x3baa927557]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_17 : List (List Nat) := maskRows q41W [0,8,1,3,2,6,7] [27935,3368151067,4048923,20383,10015,2127578519,5407442199,2560795,53023,15022111,18079,5113247,53279,10559,38079,1504415,1498399,1516959,57919,31295,82111,15839,23743,23741,2863,23775,23773,2895,9039,18527,4703,1375,8927,10335,5983,58047,10175,37183,35135,11612703,13983,8843807,10655,1069623,82239]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_17 : LevelN true q41T 6 q41d6_17 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x339b9557aa4f7775523baa92ddddbcfd1755240557,0x5c077a976a819d5293e727bebb777777d552939b955,0x558eee5d8ea4b963155dea95aa5aa976aa9523354c1,0x9552492420681152763152f55080551c208354c9,0x1aa176ba2a9a04905006aa9b00124904553354d8,0x20015470834ce8a982a8600000411bce854c3543882041,0xa2a82fa154e6f2d8e5719720925c390aa1c9,0xd4cb5442b8]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_18 : List (List Nat) := maskRows q41W [0,3,2,1,8,10,6,4,5,86] [355423,161887,8552535,32855,123999,136287,8566877,53307,154909,8595741,436255,161855,8674589,8558623,401455,180764719,658495,659515,180797471,84031,12107807,12394527,254015,32628767,32522271,32421919,300091,446519,447543,347195,660543,661551,281807,281775,662799,117511,110351,20231,19143,15381127,26311,663759,8847,8846,664975]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_18 : LevelN true q41T 6 q41d6_18 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x34cf6c5c4ec55ee55eaa72a9d66cecb5297d7d31939e733,0x6732eaa4cfb732a9455fa267364e4c2c777e,0x5e2aa35cf6e7de5ddf9c3bbb1f955f9d8c77,0xbbf3b0aafd124b362b273e339f19cf1188e,0xf7777777760c1d1ca56849ff60f6f4bf1efdea9e,0x1aa7dfdc492ee7bf7fdf111a]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_19 : List (List Nat) := maskRows q41W [1,0,4,3,46,5,2,6,91,15] [665711,967,21863,12103,468583,49511,26055,21310791,666671,235178087,8802407,8527,35271,10695,241871,468175,118119,31079,31807,15396923,177215,134207,15380511,18591,58431,667695,8547383,55867,671,21567,11807,242231,328247,56863,138303,20482103,20457527,49215,25759,21310495,21540919,8223,402591,34975,10399]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_19 : LevelN true q41T 6 q41d6_19 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x29315577ff65eeeeee8a2e8e9c516daa81bcd2aa81d52,0x13550c0940495e04aaa12b5196beea7efbeeec3d87bb0e0e,0x31d812aa8be2fdfe3aae0732a5a1eaa258129bafdd6849fb605,0x4bd546555cd549a352213c7457efbefbefaaa5e]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_20 : List (List Nat) := maskRows q41W [0,1,2,19,5,3,16,6,4,46] [242595,328611,669491,670515,118579,31539,671539,672563,236011575,20730935,283815,182335,242751,20556831,109743,31839,287807,134239,170047,15354941,8538206,16203837,181485655,16591,21599,9388111,108216351,46874703,49247,25807,21310543,46139,19629,16222239,8539167,8303,8302,35023,10447,130223,117855,30815,51163183,37513515,27051]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_20 : LevelN true q41T 6 q41d6_20 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0xfdd6aa673f74a04dd5281552cdd6024ae94075c1375e,0x4aafbd831183109604b11d145553c7272aa9f0750915543155d2,0x56849feaa9e5ee8103bbbba2aaaba2eeee8a2e8eeee,0x1e63339eeeeeeeeeeeaaaeaaceeaab6aaec138aaadc138aaa7,0x6aaeaaaeaafaac3db5eab1aacb6d56755a556aff92fb5deaa8aaa7b6d559db49,0x76d56d557d55b55bad561557556d34aab7aa85aded464d52bff76a95f]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_21 : List (List Nat) := maskRows q41W [3,1,4,2,0,19,7,25] [45381407,45369119,11515707,4207,68372255,6511,14431,10875,5751,8815,2671,14415,10859,51311,36463,25711,74095,5743,5735,76399,18023,47723,24687,11887,24943,1504311,1498685,57119,22793759,68798103,3951135,9387671,22801439,3192127111,3867287,24282775,1506967,22791831,33431,3872031,18965236495,31781407,1536543,2388511,29279]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_21 : LevelN true q41T 6 q41d6_21 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x3b365571551346ab8aaa0edd9f6aae6ab93b4c655525c3d549a3551c1f0,0x75aaa920e3dbb4d55f55d6906abbeaac0ed72e496557955e9dbe,0x5df6ed7dae7aabeaaff6b935605582fb5ff773db6ac2db561ed,0x13b4d589aaac769da769aaecd58baaacb69d558d8f69aaf31d5818f5a,0x38f1e3aa7b1e3c752355698eac7c7b4ed38eabdd5583ac7ad6b554feb5a,0x1a91f5aaad75ad6b5b5eac6d6dd3feeefaab235ddb7449,0x3564d59076ed3b4fdfe557555066aa56aab7aaeff2aafef78fe7de,0x7deff655943f2b5656aaca12d52bf14b556540d9155962acb128aacb,0xea52615ab2f5e30f97d0f966fe6fef1da3de]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_22 : List (List Nat) := maskRows q41W [0,3,4,2,1,98] [7963359,6607124495,7935007,7940127,542047,402143,5050845199,5052064143,387935,34984351,1126559,600927,4157343,42143,7196831,12676315,2262724251,4743066075,313419159,357721495,5698079,547743,414943,311717775,397983,1605791,3721717399,1215,13759,386463,599455,4308722077,14355767709,25343,431391,431390,29503,4479023,1087,1663,6207,2239,703,3007,6271]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_22 : LevelN true q41T 6 q41d6_22 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x4e2b3458c2cd5599cbec56622acc5f438849bbbb7575,0x5d8eddbbbbb2280c2abf8fc1612480cd63,0x46b1e31ffaacc0ab88ab31fd3d92ab347ebeab377dfc3b161,0x58fefd77ff66eaa0b8f7bdfbfbbdd567559e5cf1,0xbb9ef7aad0eff156ad0df2fff6fd6849fb2ffbeab477d56977aad3]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_23 : List (List Nat) := maskRows q41W [0,4,1,2,32,5,3,6,102] [235727,35832011,35841643,35809383,35798123,25821,13431,9579,29247,20023,8351,10815,4694047,95428655,69183,24639,12959,10655263,178295,475,178279,459,17711,5423,48859,4191,17567,5279,23711,49823,153295,114895,58943,26679,15423,25917,40494141,25757,337983,40475195,7698493,338495,7690271,7681079,13367]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_23 : LevelN true q41T 6 q41d6_23 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x762e2ad5a09272ab4614aad2ffa2eee4f93627853ce7991a,0xc6b98b4b4b1524dd5703f962947249bad2d2bbfec0be,0x2fb3bbbfeeeffa2eeee8a2e8eeeefdbb7eeee,0x7aad4eeab56ad69c556ac556b73d5a82ad7f55af56ad5b1beab67aad65a5a738b95,0x7b62a49cdd649c9392724ead864a492756ccdd62955b53,0x29abd5b6e78aaaafbd56d55b69a4af1891ab722955b856add,0x3a8a5aab76528a5294556f6a52]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_24 : List (List Nat) := maskRows q41W [0,4,1,2,72,3,32,5,94] [7720651,9675,7671375,178375,43880011,3124303,4828239,95562895,70093,236367,3919,3915,5967,153487,115087,4175,3031119,3135055,95424079,3506703,15935,7698493,7904303,88639,67135,7681079,13367,4269118,29247,29246,20023,4273695,23011389,10815,197238831,6839327,41328671,69183,10241055,10228767,24639,58943,26679,15423,21371053]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_24 : LevelN true q41T 6 q41d6_24 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0xf4538ca5a57d56f6fbbba2eee8ba2eeee8a2e8eeee,0x356d2af7dbbbaadfeeab56ad65a5a7edf65c0fe49957055c35703afda969,0x15dffdaa48eab87edbfdff77da33ed56de731957155c7572605f3c655c72ab92ae5,0x4aabfaae6d1a924f9fdeef55bf57155afe5a5a77cb4b4d5c7d573d5c88,0x4aabf91a283eef790ea91fe297e56ae8d3125,0x5e29452d55d12945566ea5264a1e677733bb990c2c,0x629c497f424bb77fd6514a70b7498eb3932ad1d430a4c,0x1ab49d673]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_25 : List (List Nat) := maskRows q41W [1,3,4,2,0,36,7,6,139,25] [274340375,51163195,45623,695,7425759261,46012699,56607,415,11551,474399,5159197,82647325,46062651,16495,204298271,244895,203631647,25711,8805407,237746207,228447,43131,22647,34927,10351,228431,43115,204911,145519,102511,296047,22639,22631,305263,71783,98415,47215,99439,53431,30910,406687,42643991,12801682951,51863,66504735]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_25 : LevelN true q41T 6 q41d6_25 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x3b055d03fab733bd157455bb9a57c559b56f6695f4ff66c85dbecaba5615,0x2c7f2fedde956a0ab78c8ffd5749dac6efb02ec5fb55d50fa1,0x2b5757b698c1df9abaf43ceffd5ca877abaeae646b1d5af5766aaed,0xf23de3fb97f7f57755de7f73ee7fdff7daffbb9,0x92cabc2af13d5796d3579eaaf4da6aedf55ebad63abbb1e3c756763c757863,0x75ac752555edb4e3d55dfad6aacfd6aaf1d63d6aa4bd6b5aab43d57b9,0xed3b51568d5b10d5d82ad2ab673576ab25a]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_26 : List (List Nat) := maskRows q41W [0,4,2,3,1,5,18,17,16] [17723927579,2856659995,17723931663,339487,339999,25148983,54115895,340539,119718967,4403767,7247,88611855,5981463,4267287,5994015,54107167,5560875,5555303,4266599,5596967,5553447,5576251,341051,55809815,54611005,70777911,4344887,70719007,26070047,22607,4282647,18773535,54122527,54539577,13419,284144699,65773,23275,23211,115435,5351,5839,31439,4265878,38587]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_26 : LevelN true q41T 6 q41d6_26 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x235a1ac757c02ddbb90082416edfde20faaf9,0xf77774746a35dddddff7fef76deeeeeeeeabeaafb,0x3fffffe055f557e7aafbdb57eebbbbfeeeffa2eeee8a2e,0x63939d5f539c49ceafb8a757e55f386afdd4b04a52c12c12947a3d1f,0x3a94a52949524b2bcb57f2ae73dddfe73d9eee,0x76f67357fe7d57fedac01aac07398a2ce6b018a984ce0a5ab31451662,0x1675602d981d823f4c2c7a28ff747a3cd98fe08fc5136628a28a28a2,0x1a5aa07449d5ff1554f15604ce8bf9c55816d6451d1432ac0a04b558040,0x6b03]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_27 : List (List Nat) := maskRows q41W [0,4,1,2,16,5,3,20,18,15] [43254475854,46947,491,12107,56651,77415,50322511,684143,411215,124443727,87229,72429085,46631,431,8735,7327,56479,685215,339133,131261,155807,73887,226463,11423,62623,70846,82110,130223,163359,108211727,20524135,353615933,120176671,49455,40901663,40905759,21345319,21306635,6841375,6372683,141615,94614631,94798951,94575947,94668909]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_27 : LevelN true q41T 6 q41d6_27 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0xed645030f623b7867673ccce799bc67bb3bc76fe502b04,0x1d5608d6ff10ede6c7f43bc07dfb6af777fdff777fd1e,0x1c387bab058f74774752ad582e61aaa2b0630d60dbfac1db6b08ac277f583d614537,0xabc29d6179ac3177f9ac36b0c5c3870f61ac2f0e1ec3d87b0f61e,0x63ddd587777476739ecf66b0cce799ccef9587777561fbf,0x309ac36aa9ac3fb2ce656219ac45b62ac47a2c34c3c5dd5897406b999,0x39a62bab12ee]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_28 : List (List Nat) := maskRows q41W [0,4,2,3,1,18,6,44,5] [56927,64806431,47289887,47289886,26041887,235,17843,5555,65945,343449,219,77979,17811,5531,5523,5787,31387,343963,223,4159,5239,26221,239,115307,53871,4207,4143,29807,29799,89191,104047,17511,18543,5231,5223,35439,41071,178999,14489143,344351,96031,4330293,4355863,96055,4325685]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_28 : LevelN true q41T 6 q41d6_28 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x2aceac4d57fe6edfbbba2eac5397bbbbbfeffbfe,0xf75625dddf2b0eef9d58af7562d58bc7f0d63186b16ac66987a6822ac5fbba8ab,0x6040ea2af9b3ddddf1b3d1d1dd1ddd03a2ee8103a2ee,0x1ee8a2e8eeeeeeffbfeeeac6bbba3fdddf2b0eef91f,0x358df7777367bbbbbfeff9b3ddf1b31fc3161f9862c31e,0xe18a28ffcc314a5145863d1ec3869a08a289b314514515636d98a2,0x628bbbbbbfeffbba2eee8e8a28e8eeeee8e8e8e8e,0xc7451d147451d1d144bf3e31869a1dbdde358d6bbab0fcd34589,0x358db18c6756399eece7bb9559ddddd58ef363bab1ee,0x5b158fe59f3e7fdf3be7777777fdfe2e2f775641ddf2b21,0x7b99b7359133b3591d649f2b1ddbdeeac96b26db593f75651594d655595d3428e,0xd55755676d423ba988ac3eb15ac82b2cacb5b19e667b3dddff7fcce,0x7bab25ce6b2eac8f39ece7b3597e73cce6777564d58f73339,0x16c3339aab5959866b16f9598e6afaacb3389ce799d5996259d599f6739,0xe26b34acd6b36a62aad6acdeb23ce69a2cd63f89aabb1358bd64357dd65bcceace3359ccd34eb18,0xcab3064e7155f492588accddbb6d6693acd6960ac66b366366b3a]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_29 : List (List Nat) := maskRows q41W [1,2,0,4,3,16,6,7,9,50,18,58] [766797069,25934,623887,869033230,46351,251151,2756639,852126,745591,695,238135,238119,832055,139879,871,520791,432219,995439,2760799,409711,1048671,90237,237743,712879,2267,598235,168119,819375,409775,1048735,90301,286909,139439,431,2207,2203,598171,520351,323695,433037391,585839,897135,340031,149595,2395]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_29 : LevelN true q41T 6 q41d6_29 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x3161ac853aceb1389aced8d94f13827155f75815678c883b76eee038,0xb1800fc00008c8c84bd67b58e567ccacfdd158e985b0ec,0xbd67affbb1dfbfefeb40acfbfad06b1efd90d684d8ad0eb3ead115958fb2b41,0x1db95ac8ab45c5cad67d591ed5f2d67f8c56482b46ad1ddeb25ad209ad25eb26,0x5eb46776568e6b4adb5a5ba2b2715a6135a4d563594569b5a41ad2aab2aca76d69c6ab3,0x5fc6b4b15a755695950ad3eb50aad6b2b15a8eaaafacb3d5a6faab0acb6b52d6dad31deb4f,0x1ad469a4da7ddd5a9d6a9effdef1f77bdb4d6a1a3b6ab6ad02b48acbab41,0x5735a4d65f5a156635990ad57d5aab7]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_30 : List (List Nat) := maskRows q41W [4,1,0,3,2,6,74,5,16,9,58,29] [598587,561974,823607,2869,2357,131893,520759,1135,127,111,2764863,1434671,283707,328763,2768927,37957911,719,46619,1739,1901207,684823,526742,2485,47383,252183,1147087,1193902223,1905695,1638607,623695,2773199,239,622671,1044687,2777295,2781391,45135,249935,1108996239,1437839,1331263,28348447,2785311,30052383,266550288414]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_30 : LevelN true q41T 6 q41d6_30 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1acd17359bd6ad56cd6af5a256b19cd56f57c673bfcd5f95a6e7b398f47b3d56b47ab53,0xe2d34df7d6aafdad4beff7ad52b59c5c52086edfde9b79408ab577ad6ab5a,0xd6b6b57e56b8b2c2d56bb2ad79a812d56bd5aee2e2eb5f7d6b5f204bef2,0x38604b55afcb055fbad4b04b55b06a58352c186801961ad875296c,0x56b61c5505d85bb7f78b0f8877]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_31 : List (List Nat) := maskRows q41W [4,2,1,0,3,5,70,9,107,187] [66637551645,698399,699423,277812255,68491295,195133611,195112079,7134231,700447,32047,701727,477471,477215,14623,478495,478239,6666271,585309215,8479,8471,138050575,412847,32303,479263,14879,14543,22063,61363279,17902671,17962087,68179047,9388559,704543,241177631,68447263,480287,8735,8399,6023695,6044751,27270347,7823,705567,706591,88824879]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_31 : LevelN true q41T 6 q41d6_31 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1d630eddbbb80e10f0c2ee843a1dd0fdce8,0xb1f33faf6041ffc8d141f77bde05bb7f788e,0x1086f0c3df5f4ef0c2fdfbf7d51ebce10ff80ddb8,0xfe000e2160777421083eee42108ce739e,0x1a2adb5b5fff7bf11bad8beab62ad8d15b1ffffbc07e10886177,0x284210842108ad9115b27919c924f7bdef77bde7,0x178613ffe5b5257]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_32 : List (List Nat) := maskRows q41W [4,0,1,3,2,13,30,5,12,25] [335055,88939663,707742,335967,88940575,413759,708671,90175,64607,24732731,24715545,24813627,61502,815,687,559,257807,481935,12047,63247,32393497,58583,58431,58429,245959,245807,482519,482455,245975,245823,258263,39259,8541,39035,39007,8317,8287,34935,10359,21567,47223,99447,350271,302143,66779]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_32 : LevelN true q41T 6 q41d6_32 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x2ebfa4af39f19cdd7f495f9e187d5b2f86bdf9,0xd6cda84b9200d0ddbb5a03756cfbb76e1a1bab67f6e,0xfe7deddaeefaf0faeeeeeeefaece739e8ee8ee,0x7bbb91ddd1d9ce73d1dbf8775515e87c21ada3d0c221,0xf56d30fcf56d5e]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_33 : List (List Nat) := maskRows q41W [0,4,2,1,3,30,5,111,13,12] [70295,53867,188575,98967,80415,483439,40047,40043,111679,8526895,6010927,6314015,251337759,484463,53359,53355,28978223,34991,124015,8530991,73791,21663,9418799,82652207,99503,302239,70815,82079,33047,88862799,258335,69017631,485975,69076055,6221855,291101,8811085,49439,345235487,32481815,709919,32481559,137273623,8626447,88652047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_33 : LevelN true q41T 6 q41d6_33 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x35b546ab688dbe2b7f7b398d46b39ce7a3ba3a16f0e2f86739,0xe6b6b8dd6d91badae1adb1bc30bb718b5b6beffdeeadbbbbbab6ed9f9,0x1ffbffff446eb6f9d6df081b9f17f3f9eadbf7fbffa]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_34 : List (List Nat) := maskRows q41W [3,4,12,2,7,1,0,13] [9759,8114767,8155471,8097871,8100175,5863,17567,5815,18103,21055,76095,47291,24735,10877,10621,5751,18039,47227,104571,17439,24671,41311,9279,2623,17727,20543,10813,10557,5687,17975,47167,24607,41247,11839,27247,16875,30702,24046,27183,16811,27343,27215,16847,16843,57967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_34 : LevelN true q41T 6 q41d6_34 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1f56cbef787bdaf7e7def7ab70d7bf3e3ffe4680,0x1ad96b71c62b70d680e1ed17fc7ea4d6e44d6e431d6e62b66,0x7175a1ac5f004780f7ab74f7bded7bdef7bd5bac1,0x81d5bafbc070e0e001ffe07e07e38b9,0x10012077123800001071e302b660208,0x2000041d680d01060a3878003c3ffc0,0x3a08470d77780ffa0c1ee437f781aa2fdbbc6a8c,0xf8187c3de1eddeddddddef7d76f3def777bde,0x7d5b2fbd5b2fb77bebebdeadd3deadc7cdfde]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_35 : List (List Nat) := maskRows q41W [1,4,13,3,2,0,7] [22975,1408699,23103,1399230,1391151,37488315,1388350,1410619,36543,31807,4057403,4048958,4050110,5501,5437,18239,12863,2927,2879,2863,38207,9071,10619,38139,4703,1375,8927,10335,5469,2895,9039,5983,3631415,1075511,10175,8738615,10340663,60863,60991,61117,18367,88895,1095863,25671479,18877]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_35 : LevelN true q41T 6 q41d6_35 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x308a81bcdfc2115bb56ef0e915b446dbf856f03cdc7a1dcfbaa8d,0xf8fff935bcd6f44fe79dc970079ff3bbd5bdeab79,0x71eb5af417d6b1d51dad01a820211060fe71d6f5ac7a,0x5fc1fc34e0752c5a70ee1c001ff01c0,0x40c60040838f1818c003420a06b40680,0x1830515be7783d6fbe83f93ff3fee88dd6fc377bab7e73e,0x3e1e]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_36 : List (List Nat) := maskRows q41W [4,2,0,3,1,13,64,9] [27199,27167,30519,23863,49723,10047,10045,7095,13886,57919,57887,6327,34878,48447,48415,13375,13373,7259451,17048123,7253559,90175,90143,7855,7727,8367,31039,34111,11959,25015,40254,52287,52255,2770767,48735,1871,2907,15707,64347,178011,48731,2817615,148244047,148457039,48719,2305009557]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_36 : LevelN true q41T 6 q41d6_36 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x7cfe1ef7bc3def1dde3def7beb77bebda3bbde,0x47bd1bf6a37addf4777bc3c7bdeef7bdddddc8,0x1eeee8dd6ffbaa07f56fee7ffc0f0f7a18776efffeede68f5,0x3eddf9fdfffc08c1eddbbfffdeeedc3798dfd7d6b48,0x515be46f54b15701ad6ab80fcbf906187de28f7bb76eabf3eab81,0xee0376ede7eb752d71bfceeede7d4b17be8f7bdffbdef39,0x3f5ef7bdef7bdeadd1b9aa3fdee1ef7bdef0f7bdee,0x67ddef7bdbbdef4fdef0f7a63dbbdef0f7bde,0x48ef11ef0f7bdef7777bdeadd3d5c17bdef46b39,0x6a08adfe1]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_37 : List (List Nat) := maskRows q41W [4,0,2,3,1,6,12,62,10,5] [153217055,183583,184607,595709983,716863,22651,717887,85087,490063,118095,53595,719439,11958799,213874767,400456207,31055,52000847,599225375,6974494,6966302,47779901,720959,79358007,108607,12049463,79247415,6937623,79241239,8856861,20563189789,300835351,75013651,27353135,6905887,75020343,721983,723007,66717,184479,183455,61598,26779,58527,58525,40091]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_37 : LevelN true q41T 6 q41d6_37 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x2dfd0bc2df67bdec6043e6fe15bbfa370d6d70eb75707bb76e,0x7dbb9b82aafe0083e2479008f78780,0x20f88f3b37acae11762b9f5709b3def0f0f0061,0x611e0083e1e468201f7878020f87a1,0x3f59cc6a359cc6a35d1d5b77b1559dee9f779dbb779cff,0x1339ca2dda94a1eeeeeeeeee8618a2]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_38 : List (List Nat) := maskRows q41W [3,1,0,2,4,28,7,59,5,62,25,6] [34189854,221711,86559,81830430,557583,197151,213527,223375387,266637,221691933,267541,51258581021,235581,94910493,110717,34191420,319551,735293,198717,102525,92215,434271,172143,90231,41083,434299,434235,434267,172139,168043,90227,286835,188539,2902047,516494,525703,1963287,78561423,1963399,46471,46215,251015,61505927,173017755787,2416226439]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_38 : LevelN true q41T 6 q41d6_38 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x338a73fff631dbce73fff86185bca28dea187dd313,0xf878d70b39fbdef6ab8694ab853eae1b5987eab6eae1f30d70fba8f5,0xec86b88dd5c40c6057127deae2b5ef3d6cb5c49feb8ad56cc3eab87ad97f,0x9ae2f5e07deefaf6bc7bde1fd718078200835c68,0x413e703f15c63fff8240208248040,0x24135c58ae371e3ad9800340686b5a000d01a,0xeb80f2494e79c92db9ce673d95c735b44a2ddb80,0x8000880908a297cae3a5b5938b04a5296ed4a52,0x321297c]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_39 : List (List Nat) := maskRows q41W [0,1,3,4,25,2,5,43,10] [13475608613,25610791,4290855,16218151,64603,6387694697,41811027,50455,26035223,34787069027,34803809379,5342515461217,4348715,54636623,110863,26095631,208031,208543,7327,7913643,7696558,40623,4276397,16557,62127,68271,4283563,7455,16196637,364127,246367,246363,21728799,51973663,5967391,52399647,51743,100959,364639,5407,25990175,19487,101151,365151,304156207]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_39 : LevelN true q41T 6 q41d6_39 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x27713f9faddbb539fe6733f924924eeff39,0x194b3996ab8fce732936f571f5c8673296732d57239ce652,0x1945294a5bb42424009012129279ccf396de,0x6b91cd724df745b9b20000088002b93cd2bf5ca687e56b93,0x1d7ee6b94a587c36756ddf9d9d9686b5bb76b76b5a9452,0x6528a3da94ab95ae5b35cbb5aae62b99d0dd5cd4a2fad4a5adc35a,0x1ddad6b48d9b16b97c5]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_40 : List (List Nat) := maskRows q41W [4,1,0,3,2,38,10,17,6,56,5,9] [364951,475535,614811,229787,133337,110994461,131293,208011421,495835,544987,661721,190675,434333,1392861,2930191,131869,1405215,741663,33311,660253,156191,283227,328283,1405531,741979,156187,1868379,87079,65639,55518247,616891431,32815,237863,2343,991535,741679,719911,564263,334887,134183,2151,155695,2932783,2937902,1679447]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_40 : LevelN true q41T 6 q41d6_40 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x3fa9ae5b7dfa9ae5f7cc3eae634c735ccfceadbb528bbfdfc52,0x1865f22f7b71ddeddf5bb4feee62f43d5b762f43eec5,0xb3bbbbb398d46b39ce739ae6e375ce46eb9dae7bbbbfee861,0x30c3df55ce7d573b5cfe7a14fab9e422187b90842108eeee,0xa108ae83bb39861e4430f7c861ae850846739cd7450c39,0x1cc30d6ff5d07cf9c886ba36767938a82ace735d17d7d430d419156fed9,0x317d430c5177430f7777367b9b2d9eeeeee8a2861,0x1eeec3dd862e8eeeee861]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_41 : List (List Nat) := maskRows q41W [1,2,0,4,3,5,20,53,9,84,26,131] [296015,46159,27422751,548701214,34063,24179727,30991,109081870,24015119,548697358,2941231,1013037,333871,133167,497711,546863,2947343,47375,156943,815671,45719,62055,31240028679,295511,905815,45655,250455,320023,33303,888955,1642659871,739733535,55365693,815227,678391839,651423,319647,889075,1642659991,739733655,55365813,815347,678391959,295127,295063]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_41 : LevelN true q41T 6 q41d6_41 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x6b9b15ce6843508d7415c3d4255d08ae92a14ae936574596a28b6542f5d2270c30c3e,0x16cfd6c4aba56a83d5fd24db5d7f72a1f73aab87557,0x1701c3befc02aae4020924140de26c,0x2ebb21de1c574b02ba6c15d3fc6f5d352adb2ba76b789ff424e778fc574b5d460,0x1aea7e52ad88aea2ba96981dfffc0]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_42 : List (List Nat) := maskRows q41W [2,3,1,0,4,20,53,10,6,15] [226415,239,62575,223311,163023,162895,79951,8271,103503,10447,38991,180431,20521021,188309565,24765,51994685,91933,119582,154391,58135,737567,231711,738591,8255,8247,102244375,250282645531,92940827,76443,61378591,37047,103487,61378615,295639095,295689247,334598510619,27269179,33435,27319323,8593439,10423,5235767,8593463,46982175,223295]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_42 : LevelN true q41T 6 q41d6_42 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0xffbbf633f9cfffd8cfff6309018c1f801c8,0x16307e003b768139fffb19ffec613fee1b97f,0x2c5ffe1633f76317fd8bb3de1ed9e87c079c0,0x40009ac1903c04147878f8020115d51aeaebaa,0x33f21dba378eeedfeee6fbc3bb7]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_43 : List (List Nat) := maskRows q41W [1,4,2,0,3,20,71,10,77,5] [122975,162879,162911,319,311,220719,739899,282422813,740415,741935,742463,351434269,38975,375,743519,744543,70775,82039,47215,99439,70751,82015,47199,70839,82103,47279,99503,123167,123159,368918686,247939215,745631,13930651,231583,193695,32568351,373178526,289685662,301653021,47165467,362783,362781,494877,307483,746779]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_43 : LevelN true q41T 6 q41d6_43 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x3086efb837701dc0000dfa00dfa1d5d6bac7,0x16eedebac6fbb75525edcf5d6e2c1aeba961dfd2c35d7220d75f8b8b5d7ee1b80,0x8007eaeacf2fee7d0bc3549f8f9c31d8ec7,0x4018c018c410eeec63b800075577df8,0x1106bb001c3b8031d76000c62080062e28a58441,0x1037e8]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_44 : List (List Nat) := maskRows q41W [4,1,0,2,3,10,23,47,6,7] [66643999,66524191,68237343,5607511,90736590871,294967,52264983,115086395,68295739,144591,239,294431,10831,81231,244525327,8552781,29037675,68192363,8550509,8552557,8558671,139806,32514078,236062,273947,5859479,748703,39071,120877087,624636959,120174735,120198175,68301855,751775,671,667,47279,752927,21390607,21418263,193823,753951,754751,21597231,21598263]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_44 : LevelN true q41T 6 q41d6_44 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1a5b296ca587ea2fa6ca228908422289088b17161f00d673b22,0x1a593d0d5280c308fc0da40dbb40fff86127fddbbf,0x20aab90082490411e0083e1e75,0x185bb7861f6ec5f90c3f3e7a1dc07a102b8803ce00,0x200240ac35005711e0041828f9b1b1fec55fd77ed8,0xfeb424fda307b67b67bd190c2affa97]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_45 : List (List Nat) := maskRows q41W [1,0,4,2,3,6,50,88,7,57] [32606239,755775,496703,186911,415,34991,10415,148543,47279,99503,363583,497727,399,98479,148655,496815,363695,497839,428303,119063,29085751,8638519,99191863,629723191,758047,43355,145503,102495,22871,22615,191067,80991,47695,99919,498783,499807,758847,224351,53367,364607,30846,759871,341277,341535,8948783]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_45 : LevelN true q41T 6 q41d6_45 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x3ed8c5d8c7acf6bb1aecabb3df7f5da72d764b5dae2e2ad76c555cd76fa,0x4d4984f1aee0affbeaee2bb9df7eb5da721082aae51a41,0x250504f1aee8aab9aeef46a4d278e8d779beaef7bf5,0x6bbe735df970ef5ddeabc0d3d76c8aeea094318b5e0a2b3eaf0358ebb7,0xa2bbb838c0d5785ad6b5ad6a0d201aa93b5aacff55e1ebfaec6375a07c,0xfffad7798ac86b42657670d779f1f6316b43af12bb4cd77ad56880f9c0,0x9048f7e161]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_46 : List (List Nat) := maskRows q41W [4,1,3,2,6,0,55] [20876071,20883375,871183,1084191,62655,15986719,52095775,62783,62911,19703,19647,19639,63039,38647,4703,1375,8927,10335,62815,62943,19679,19671,63071,38615,12383,905775,721832743,721838887,947119,95295,8854831,95423,12996413,3631419,1075515,8738619,10340667,60863,60991,32943,887551119,25880367,79453487,1246648107,8596151595]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_46 : LevelN true q41T 6 q41d6_46 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x23400d08207fb4fbcfeaf174769f77abc6ed9de,0x966abc6ef3b362d78f8bf7c7aaa93171d57def8fad63fbeb58eaa4,0x3aaf231fc663c7f296cd52c355fbbd792f0d795d89fbbe2bd796f8ac77,0x35e4b1ebcaeaf33e627ef8d8ff1ebcbfbe3c78f1fdfef8fef8f1d57df3e7c,0xfcc75e6b1f1fcf9f31fcf9f3e7cf9f296cd6a96cf9f3e6aabfd6bf7,0x1669f58ebc5aaf37daaaf5d9e753eaf2762fabceaf1abcaad62bcfe6f8be,0x7def78d52bdeedde7]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_47 : List (List Nat) := maskRows q41W [0,1,3,2,4,6,13,41] [124767,125023,63055,191327,37072475,56159,13431,21343,51551,7805,52287,86111,6842685,191551,191807,51768891,1766431,51981883,20722747,192063,192319,1769759,26200207,21798458903,26211383,26205757,5815,5799,18087,1718446,9391,2735,17839,20655,8738343,8750631,8747535,8784655,2140463,8744495,2166331,58175,39479,4738615,7673399]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_47 : LevelN true q41T 6 q41d6_47 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x307f3ff3fee355e7c28fcbfb757a03d0f9fab6ed9d9c5,0x38b5e89af4b4f5e8d7a5a8dc6f7435e063d0c75e0002bd3c6056f2208,0xe801f3e003e56f407cf9f1ebd3f8ee07ee34063,0x40c680318d04040d08206f80df6f801bed0,0x840df6fb7cec77770156bd40ef05020b87777,0x5dc055d046f821ddc0e8280e1bfabc1000,0x8adec57875eae863a5b318]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_48 : List (List Nat) := maskRows q41W [1,3,0,7,2,4,41,40] [1773590055,1245209383,108095,62783,62767,20287,20283,63007,108319,36671,36667,6817598,192559,89675303,223,215,5743,18031,88671,66111,77375,5711,17999,192863,14431,14427,66143,77407,9311,2655,17759,20575,11871,193071,36535,25783,5807,5799,23103,23101,91453,36503,25751,5775,5783]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_48 : LevelN true q41T 6 q41d6_48 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x457ac8c61d0f0c2ee843a1dfbabd4f01e7000,0x804d69081e020a01861770369036ed001,0x555ca000412483e1e03ce00048,0x45692802bd7f01051ff57ad4b37b81557201048,0x246abd800684101ebd9d3bd7b48724161249,0x12aae5c9db5edeb5c6bd9d558157855798f5560d5e355ee9c57b75610,0x3aab0c57b35ec002b791040af72af00068010456f4057bb5788,0xc1020a0953fbd7bc8af7e09de925ebe082eeeeeec,0x595ee57baeffff5f0d7c5bddbb6be3db5f257b75f1eabe4af9457cd5f38034c60,0xfe0018f1808dbb56be8456942bd918f1d7d28c78c0d57d5a,0x3ad6b5074054a1ad6b5aad2f48d57d7a82e835f60aecbd5ed1,0x2aae6be9d1a9449724a38d7db5f757de5084155728,0x1d20941413c508afc11b5007722bf17702bf240,0x6bf35015457a81020d7e80015faa0082815ec8000,0x7184040d018f1d7ec8035075ad6b5ad6b4208e,0x1ed6b5a77d57ee8d57e5040]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_49 : List (List Nat) := maskRows q41W [0,1,7,3,2,4,40,9] [5707,76379,17999,48991,23135,23127,91479,223,11871,193311,193567,91695,36535,58175,126239,126495,7741,39471,193855,74167,4738607,161453615,7673391,5807,161666607,4743983,13375,13359,7253559,52287,19007,7869,8381,8255,8253,31039,34111,18095,11959,25015,40223,59935,1685563,105432891,1292843307]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_49 : LevelN true q41T 6 q41d6_49 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x75511015fc57f3ad6b5aafeabfbd22bfcd57d7a835b90d04040d0,0xc108d57fba83ac7a457fc88234aa3480355ec01ad0,0x3a006abd81a40035ad68680d69558b5fc1de9,0x5debff457e15faed15fd3a2c0016009af68aab9b00abf5afdb55fdeb46bff,0x92e49471b00ec04b014a1082aae51aaff35a4128,0x4a09e21c580d5f8d7fb06bf7afc8030c23f008dbb40,0x20aab94000824904086111b000ab12af3,0x1007abf1afc803b58c1f8046dda002aae40,0x9049208000dc00005577576d69a8000828,0x4015f457e800adec002ac5abd4015f5eaac7b01ec08b026c0a46b1eac0b,0x8b032bfdd6b1eabfeb03508861446d08422abaabb108d57ca6c0bd3b7,0x7de23d5b70ea892a9cf757cd603775819607776d22c0f160752c507c8,0x506187ff234507dffbde41557f234507dde,0x3e4798ae8]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_50 : List (List Nat) := maskRows q41W [0,2,4,3,1,6,9,82,78,35] [421975101,830,27322415,382,297086,780351,781375,70974,82238,47415,99639,507967,507965,209654843,68409403,85343263,423574575,782399,783423,121878583,652660797,113365053,154679,111775,111711,92911647,234043,234139,75935,223,233631,233627,785563,47263,75895,510015,33327,31335,33383,437359,253053,149254203,149125167,132937775,367711]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_50 : LevelN true q41T 6 q41d6_50 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x2c70dfc2c10c5838b60823d8d0842118d18d05c1f431b,0x7643eaf5fd0ececc1f9f19608e6c12d6730c3ef7e7df5c7f,0x8fcb7f788b04c9f5793e24b07e4902c14b05415,0x2a4a0681049f62f5827b33faeccd82dd60bfff3faa82c16,0x2d56ad60c0cd831d89]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_51 : List (List Nat) := maskRows q41W [0,2,4,3,6,1,9,31,29,5] [786543,439391,139011131,167199,140575,284763183,342303,205983,504955,505979,157821,85539887,102559,343327,124191,136479,47447,124063,136351,215255,112855,47319,99543,353343,353439,208031,70815,82079,47263,154743,160883,9933148205,32428077,306762281,307614253,77326354471,425287207,129159719,24109926439,92940391,76615,76487,93374511,77326417935,361337899]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_51 : LevelN true q41T 6 q41d6_51 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x23f676ccd82fdd56ce6c19b0686c6e3f1c2c1bb067bfeb06ac1ba59a1,0x77f60e66c1db07a966b071a6bfe6b360fd8419a59b2aceeffac21cd83f9b0821,0x61ce6187de458450eb51b861d7d6b528ac11d4a524ec123e,0x6c223e9e29d4e739fe673]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6_52 : List (List Nat) := maskRows q41W [0,2,1,4,3,10,9,5] [35578959,6453149,128407,91168411,71786015,92827,17260091,121295,17291151,110199,35600671,28370719,35581519,2989627,110455,6888987,60946719,55421,6908571,27910203,32170127,33448135,128207,57303243,127951,21103,86647,111471,75133,110647,196927,197183,17477167,20681263,92442135,197407,93507095,8180247,8168733,8180509,197687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l6_52 : LevelN true q41T 6 q41d6_52 := levelStep_fast (nl := 696) (nx := q41x5) (hExpand q41h6 10 11 1024 2048 [0x1d8961b05a6ebcdb60b99cec18c452c07114b05830586c23dfd8471afdda,0x23ddbfb08fac1fb08234ddbaab9556798f8b61239f79fde,0x7def1ef78927bde7f7bc5c9249771a,0x5fbb4ef0c2fdda5572c62a97]) q41cfg q41l5 q41n5 rfl (by decide +kernel)
def q41d6 := (((((q41d6_0 ++ (q41d6_1 ++ q41d6_2)) ++ (q41d6_3 ++ (q41d6_4 ++ q41d6_5))) ++ ((q41d6_6 ++ (q41d6_7 ++ q41d6_8)) ++ ((q41d6_9 ++ q41d6_10) ++ (q41d6_11 ++ q41d6_12)))) ++ (((q41d6_13 ++ (q41d6_14 ++ q41d6_15)) ++ (q41d6_16 ++ (q41d6_17 ++ q41d6_18))) ++ ((q41d6_19 ++ (q41d6_20 ++ q41d6_21)) ++ ((q41d6_22 ++ q41d6_23) ++ (q41d6_24 ++ q41d6_25))))) ++ ((((q41d6_26 ++ (q41d6_27 ++ q41d6_28)) ++ (q41d6_29 ++ (q41d6_30 ++ q41d6_31))) ++ ((q41d6_32 ++ (q41d6_33 ++ q41d6_34)) ++ ((q41d6_35 ++ q41d6_36) ++ (q41d6_37 ++ q41d6_38)))) ++ (((q41d6_39 ++ (q41d6_40 ++ q41d6_41)) ++ ((q41d6_42 ++ q41d6_43) ++ (q41d6_44 ++ q41d6_45))) ++ ((q41d6_46 ++ (q41d6_47 ++ q41d6_48)) ++ ((q41d6_49 ++ q41d6_50) ++ (q41d6_51 ++ q41d6_52))))))
theorem q41l6 : LevelN true q41T 6 q41d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l6_0 (LevelN_append q41l6_1 q41l6_2)) (LevelN_append q41l6_3 (LevelN_append q41l6_4 q41l6_5))) (LevelN_append (LevelN_append q41l6_6 (LevelN_append q41l6_7 q41l6_8)) (LevelN_append (LevelN_append q41l6_9 q41l6_10) (LevelN_append q41l6_11 q41l6_12)))) (LevelN_append (LevelN_append (LevelN_append q41l6_13 (LevelN_append q41l6_14 q41l6_15)) (LevelN_append q41l6_16 (LevelN_append q41l6_17 q41l6_18))) (LevelN_append (LevelN_append q41l6_19 (LevelN_append q41l6_20 q41l6_21)) (LevelN_append (LevelN_append q41l6_22 q41l6_23) (LevelN_append q41l6_24 q41l6_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l6_26 (LevelN_append q41l6_27 q41l6_28)) (LevelN_append q41l6_29 (LevelN_append q41l6_30 q41l6_31))) (LevelN_append (LevelN_append q41l6_32 (LevelN_append q41l6_33 q41l6_34)) (LevelN_append (LevelN_append q41l6_35 q41l6_36) (LevelN_append q41l6_37 q41l6_38)))) (LevelN_append (LevelN_append (LevelN_append q41l6_39 (LevelN_append q41l6_40 q41l6_41)) (LevelN_append (LevelN_append q41l6_42 q41l6_43) (LevelN_append q41l6_44 q41l6_45))) (LevelN_append (LevelN_append q41l6_46 (LevelN_append q41l6_47 q41l6_48)) (LevelN_append (LevelN_append q41l6_49 q41l6_50) (LevelN_append q41l6_51 q41l6_52))))))
def q41x6 := toC16 q41d6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n6 : 2381 = q41d6.length := by
  simp only [q41d6,List.length_append,q41d6_0,q41d6_1,q41d6_2,q41d6_3,q41d6_4,q41d6_5,q41d6_6,q41d6_7,q41d6_8,q41d6_9,q41d6_10,q41d6_11,q41d6_12,q41d6_13,q41d6_14,q41d6_15,q41d6_16,q41d6_17,q41d6_18,q41d6_19,q41d6_20,q41d6_21,q41d6_22,q41d6_23,q41d6_24,q41d6_25,q41d6_26,q41d6_27,q41d6_28,q41d6_29,q41d6_30,q41d6_31,q41d6_32,q41d6_33,q41d6_34,q41d6_35,q41d6_36,q41d6_37,q41d6_38,q41d6_39,q41d6_40,q41d6_41,q41d6_42,q41d6_43,q41d6_44,q41d6_45,q41d6_46,q41d6_47,q41d6_48,q41d6_49,q41d6_50,q41d6_51,q41d6_52,wireMaskSize,wireBankSize] <;> rfl
def q41h7 : Array Nat := #[268441855,2367871,4596223,2302591,993983,4934339,12012231,5001929,5657291,22500045,17191631,932575,15087,2833151,465919,4334719,664831,4404511,210239,12991823,2772307,20139351,16078169,11097435,12471647,7421295,11156863,732607,2436607,796287,337663,145183,3295015,13256495,6766399,6305631,22894433,7888738,548707,85863,14110571,4740973,7690095,278399,1912767,6637511,6440911,3948511,4667391]
def q41d7_0 : List (List Nat) := maskRows q41W [1,2,0,5,4,3,14,34,66] [4911,6971,14143,8511,12607,13119,3895,5939,70719,84023,39487,4783,8879,6843,14015,8383,12479,12991,3767,5811,4719,25711,36431,6783,13919,8287,12383,12895,9855,3703,17503,5215,25215,25151,5751,4687,25679,6751,9311,9823,3671,25183]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_0 : LevelN true q41T 7 q41d7_0 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0xf1c37f2e9734cb9dd86dd2e99a65816dde38,0x17a05bb76cfe1bd02dfbbbbab5ddf0f8870db,0x146e1c21a24cc0170846e7bba40b8d6bc580b9477,0x205ce3d3c7c8174605d6d32c0bb78f6ce9c98eff63df3c3,0x102efddf702f1a7205c2c05e40bd017bf69e816dddd4dddddd4d,0x74d0d10d0d10d00114244a4817202f3bbe402f9ee44,0x35f93777740b76eeeea6eeeebdddddddd43,0xa22236dc0175802f57bdefbba88888888db,0x16db77bdefc534f1699b77e38eeda2e5c9d9bfd,0xf65fc36db402e7f40be236dfdbeeeee816fddddd,0x777777777775b6d0d111200bb4017bbdef7d,0x576eaed6db6db44444444bdef7e3ed34b,0x3c714ccd3f5b7f572e2ecdfef65fc3605f7e817e26db,0x7ede99734b9e386d807302fe01cef7a5ccba69e38b3,0x7e1eeeead7770db0301b7bbd0303bb4d3c70fbf7,0x5f7c6dbdda18182030606100398185d6c039b6de8186dde38,0x6f76f895d3c3997c470dc50eedb82322,0xc15ef34b00e7dfb817d00e7c0187bc4da658182e0039818860624f69,0xb79c00739eff63bbeff001cf86062b4e40c1818bd2ddddd3,0xa197f325bbe202fdee42afc9a06034b740c2ed7ddd3,0x2464505baf775b6f7576aed6db6db,0xeeeee8181dd2ddddd030dbbbbb7ddd232222,0xc0189803177bdee444444457bdefc71603196b65ad6,0x6d4da699c9ddb5b32d6b536a6699b66d9fc3,0x40c6bf86063b78e37776cbed7dddd5abd7adb3e3876,0xe36dd9b6f76df1f16a69031fadb6dbde38,0x1ddddb5ed7bded996ccb637806438e38ddddd,0x3b9a0646d96cc6f332d6dcddddcccc0324feb,0x1d0327bbbb7777bbbb7fa0653eeeeef16c9b7dfb6,0xc5a9032a7a065a38b5b8b5b32d16cb7f6b659b032f6,0xac96dd3b5978198b5af7efdf300cc817d8ff33b6f8cefdf38,0x738b716c007ab1f8cfb6b5ad980669e30336b1b5be80b1c33,0x773772f802c738cb65b38b5beb79c77cb77e177d,0xeee7dcfb9991f1991f1f7bf7b66019cfb0b0e2d6007b6,0x36e38b659b033b68b5b776c6765f6be5ad6b2c96,0xe77ef6fec065b2d6b5b3f033d998bc0cffebd7f16b66536,0x3c5bb81a0bfdfb6a40d0e9ee6818fdddddccddddddc,0x1dd3034586787e3f666666019ec0343dbce4e6101a3c,0x40d22017e4ddc034b956f201a6034fc8edc37c3b636fbf7b3,0xdad996b5b32cdbb6e95ad703516b5eedb77,0xdf8fac01eb7c7dcc8b3e1b6f8e3eee97dbfdbb,0x3f0dbefdf19762b01a32fadb6fedf8b01926f8e1b,0x1035377f5fd606378a78a5b8ef1dc0cc819c03485f5f77c71c3,0xf725cb8bb206aae06aef7ecf65bfadb77bdf40c7696bd,0x3bbbab28193dddddd594ca00cdc019f8f7fedd22222,0x14246db6dbddbdef7e4bdf938e38b003d6c01e81ac,0x6d996f8035bbbbbbb65f6bc379000f72d6b681aedd,0x776f91806bdfc3d0361bbbb7777bbbb7f803637dd,0x1dd600f5b6f8e3878db7bbbbbadb6db,0x2e8f8b5b40d96eeedef7bb6debdddd6dbd,0xeeedef7beeeef0f87c38007ae1b78c9bc,0x171f6c06ce08f4b74af7bddb790065a0af76f8,0x38c01eb7c70de3b7dc036999bbb847997036b997,0xdde36f19636c0db66665dbe238b716cc8,0x36b4003d8a23222d686c0dbdac7ba778037006e622f7,0x18036d9f6d68803751006ee00de01bd8586eeee9eeeee81aed,0x777740d96eeeee6eeeeee9991181be333333,0x2671859006eb2300cf464601bf203805569572ab40e081c2ab581af,0x3c3e1f0c0e1e36db0324ca322c06f00ab01bf2fadb2d,0x1d2b81c4b81c5bdef76feb6ddef7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_1 : List (List Nat) := maskRows q41W [0,1,3,5,2,4,27,11,8] [32808507,4693555,46875,38771259,38768179,38770227,335,25679,6767,9327,13935,8303,12399,12911,3687,17519,5231,5735,52335,195183,195615,88223,106135,50271895,11935,33951,7069,9629,8605,12701,3991,3989,5535]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_1 : LevelN true q41T 7 q41d7_1 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x1e3eb007adf1c5b323eb6feee97dbfdbbf86db,0xbfac80defd03805f5b6dfdbeeeee81b0ddddd2dd,0x7775eeeee8193dddd2322226db803370067ef7,0xdefbba44444444db6db77bdef6b5ad6,0x36e38e2cddb7776d6b5ad6b5ad6b376dddd,0x76d6b5ad8de6e6eeee666681c6ddddbbbb,0xeeeee3ef9df33387c378de3823d2dd2,0xd52f7aa36f3332edeefb777def7bdef7bde,0x1f7bdef7bdedddddddddcddddddddddd3,0x13223038e666799999999569572ddf6eefbde,0x7def7bdef7bdef7bdef6eeee81c6ddddddddd,0x1ddd2322226dbbdef7ddd22226dbe38,0x785a00fdbac07216af5abf7777756a94b6f780392da80e52f,0x1542b40e5eeeedeea5ab56af60731e81cdddddbbbbd,0x1dddbd65f7dddd600fdb6f8e386dbdddddd,0x2d4db6db6bc0e750bf40e7eeeedeeb56b6deb,0x1dddd6dbddddbdef7dddde1f0f87000fdb,0xb80392db26a6d4d781d085f047a5ba57badbb,0x16d5007460af76f853007edf1c36a6a5994bd4ad,0x1dd511ad55c0e92957bb6d40729b64d4a6dacca,0x54a55dbe16f0b617c2f85f0a5f0bdb03a6a52fdd3,0xdd7d6007eb57def0b3297af54401d4885e0756160a576c073a8a38,0xab85bc2d5003fed8024a94a5ea5294a501d66a6075c024c280ec2cca,0x99eab755752f5bc2d5bc2f5f0dacca51ee9deb2d,0x6f1114444297a94be216603b30b0e14b401fad571c294a,0x16c0ed297a95bbaa335b5957529645ebd7d5d7a9407454a,0x15297aaae076d4a03b95703babf77774f777740e5eeeee81cf,0x3bbbbbbbbaaddd3322303bc666666670a2,0x2a803a8a8501db8542966203be5569572ab40f02cd56b5fc3e1b,0xb6d93baf54297accb312f6d96e95d7dc0f0def7,0x1bb6bdb77bf0df10a542f6d96e95ef7bb,0x40e636db27703aa07640ef92f6db7777beeeee81cdd,0x3bbba5bbbbaf777777776e464444db,0xb803af00772f7bdf77488888889b6db6ef7,0xdef7ad7bdeb5efc5f85bc2dac00fc0ec01dd03c156d6bc296aaf7,0xdef7bdddddeebef7b9e9edd7f0bd6803f5b7e385aa,0x5517bb6d7dc0f15eebd7eeeaf335f7bafbdeebef7,0x2b32f59aadbdef7bafbdf8e38e38e21ba2d996dddd,0x56a94b6666666676777766666cf1e81e3dd,0xeead6a7bbbb6cb2ddddda69e1f0db6db,0x19e2789999a69b665a08f4b7496a94b5ba69,0x69dddddddddddddddddddddddddd999,0x19999999993322303c96ccb2d5296db32cb54a,0xadb6596effb0078f77777774c8c8c88889b,0x16e288a2f7bdf7789f99e1cd34b6db031806b1b,0x2ee0721be1ccbe38a69b01e503cd62dd25a079ee07a2f75aa,0xc36ed603d257bb03d4db20120ef4d3db017fb76d6b7169,0x3c4da7fffb65f6b65b8b713c4db32cc0f3303d7fd34af,0xdadba765f65b334f0f8a5f0db8ccbdf8a629,0x1e1d2db6dbb81c96e66df1f16823d2dd25b7,0x6eb5b972e5ce4da6777648e65407b2656ad,0x665bcc529b6da80e536dccdad6b5a6df16,0x6d6b4f6ca03db32c0f77f6955a4cf677656caa69c,0x78e38b53c5a9a69b71f0de4c9eee2dc5eb666d6,0x6d6b7c5ad0bedf11feeeec1101e9cccc5294ad3,0x74f40b6e8180ddc035dbb99baa0397baa56ee981ef892,0x19c9c954aa7677777777f22edf33fff31557,0x7f56e9eeeeeeeeeeeeeeeeeee9991181f0,0x38678a3356101f1c51575655f15481f203cd4f007cfe38f89,0x198607ab3b17c580e62fb7c01f12]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_2 : List (List Nat) := maskRows q41W [0,2,11,1,3,5,4,9,16,10] [9759,9399,9751,116799,52838463,6027295,109631,133151,42614847,42605599,16687,25903,19519,7455,35119,447,431,60479,799,110655,165919,72879,73247,31871,21312631,127099,26749,58495,40061,23010391,27887,21631,16991,24815,77947,49279,21306455,26207,8287,7391,279675,53373,65787,65659,159935]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_2 : LevelN true q41T 7 q41d7_2 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x24444db7007ae165bdef7d2d2dd605bb758181dd,0x40c701b0ddfc0e36edc0e6eedc03d1919111136dfe07ba3f,0x6f7bdf769b5a9e1be2cdb2dd25b7badb376,0x1b59b6ecdb6ef6dec7a4444db7ffffff7,0xdef7ddddddddddddddddddddddddd22,0x12222226db6dbbdef7a69a69a5b6d93,0x2e9a678e26c07d22d047a5ba4b6f75addad057,0x6edd80fad33481f6e8f74f7fd2d2dddddd2232,0x4c88c80fbc494fffeee101f8c5157570df11336,0x5f1c3a692ddb2db5ed4d2db6c9bb5007e09b,0xb77b534d3bbbbbbbbbbbbbbbbbbbadb,0x2c8c888ac07da2cb6f75bbbbbbadb6db76,0x122b2d225b6bd96d334bf8b01ce3d2d32328992,0x1ddc2a314542b7f4dd031e06cb776b81cfdddd22fff,0x1b5a80305996b5a8a28a328ccb5b300fce5002af8ce38c,0x680163996a001edb2c07ead6b5ad6a00c1e5bffe85f96ccc,0x2be8fecbe9a69a698030968cb64444534c3607ee638,0x1e38c93dd35b007f00fec42d54666666401feccc8c,0x103ff0b0d3dcd030bbbbef6e6eee982003c3333cc,0x7332803fd39393808041011505baaa0101a9dbbb7dfbb,0xb7664de5b2d9966ddacdb76b8204e38a69,0x1e3bf7b02056081982076f32cf86f8e1d9b78c9b,0x103ffd8810097626db77bd34f0f86db6dc4c482022,0x1a697c70cb74968208b8209bdd6a982056ddf7fd2dd,0x758186dddf7b68dd32a288a228dd22226db,0x5bddbdef7e1f0e9a5b780641b6f26729a78,0x16f8041447a5ba4b6f75af332cdb5af77769,0xd34eeeeeeee0191ddddddddddcccccc332,0x1235977775699adccccb66596e62db66596957,0xadb6596b6de659e3cc6f32f8ecde63,0xba3628a2088888c8db6f76f7bdf7fddd,0xaca064f7774ca8a375bfb9c5b8b01d001a1f146714f14b,0x9ed1602e006580e8db00ac713c5334f134cccccb6dbc,0x5e3264d4d5c4cf14f1c53df33b92e5c5d9f9501d2,0x54aecf666665b99bcdef7be5f00dae6665fabd7,0x2aba80e9294a54ccde40f65ef7be6665fabd75294a,0x72666f7e3e4039f1c534f110065fb81d3aa5a2232d6b456,0xc0187ef1603316b77efffbdfd5217803f5eb6a8b6d6cb5ad16,0x18b5ad6b7f6fecbecbed1996ccb020b8fe6633b7c,0xe7bc05ca233322ae0752233fccccc8fe3f8fe3fc,0x1ccc57f0add99cc804191980834107017dec5dc0ead53b1658105820d,0x3c5b8b01740310066b00eb280f6f14f1481f9c3d02ea06240cdfbf03aeb381eea28d,0xd1b4194f7b6762041ff640ec8125f8e278a669e26999999,0x564b2c96b5ac00f6d6b67f6fecab2adc77efc02106fe29f8,0x1e38e2d49ae5c7d952bb333320847f55b802f1c7c017703140677b81da,0x55c53c53603f587b2056267fede6664024ce4cfbc05e40ac0158,0x700cf660158501db52965ffafc0ac7e0563fcff333314a5280ac0212,0x2ac0423b451a4605e80c5819ff01dcabff45005610109f4440853a2dd3,0x4810ad722200e8446848644406880df1154038e455c0ef1157,0x81002e8880f781f02232223220400550ab957820418084b410b017e,0x3bb451b30068fc077c09f01f1040380835d9be1f14f14d9b76,0x38ed4f7a7bdb331f0f86dbeef8e387dc972e2,0x7b2085ee0786f7ecf66f6cb5ad7bdefdef603516b77ef7f7bf,0x354baf03c37bd52a96b65ad6bdaf6b5ad6bdaf6bdaf6,0x3997bf0c10c36fb8219f02067c7148218a78a6669efc71df8,0x2db7c7008688d712e5c5d9bdfb2c0f9b6c10202076d93,0xdc107020f042c4db77bbfbc7d5ed821b2]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_3 : List (List Nat) := maskRows q41W [1,2,11,0,5,3,14,34,66] [69440575,6967,14143,8511,12607,13119,3887,5927,70719,84015,39487,251,219,14521,6839,14015,8383,12479,12991,3759,5799,46683,6783,13919,8287,12383,12895,9855,99967,3695,17503,5247,5215,25215,25151,39551,5743,6751,9311,9823,99935,3663,25183,39519]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_3 : LevelN true q41T 7 q41d7_3 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x3c020560861f0f8870db6c9b6e1c11914b,0x173008720af76ece9043a087af169043f1604411f82210444c1118224,0x6658225e8f61d3918089a160089d822897208a74c10e5a4115022b,0x10459fe9e816dddd2d2dddddd323223232232,0x100a9051252087c1156ee1022dc515756e816eddddd2dd,0x17bbbbbbbbbbba464444db70088e0115def7,0xdf77488888889b6db6ef7bdf86f889,0x66cf8e1b65ba4b6f75afe1b6d9360880113022d2,0x16dbbdf740b7eeeeeeeeeeeeeeeeeeeeb,0x16d91911140225804597bdefbbbbbadb6db,0x5911111115ef7b822e74ccd208bdb65ba4b6f7,0x2b5fc36d8230046208c89b6ef7b3e3876c6dbb3,0x5b7ba08cd8234046a08d811b818400e608e35b6c11cb6de823adde38,0x3bbbb7bdef7bb007adb7c71c3c6dbddddd,0x1d6db608edb6c11e0235047a08df411f6eeedef7bb047edb,0x2f5e8240ddddd6dbddddbdef7dddd600fdb,0xb7c71c36deeeeeeb536db0482db609081218244,0x1048ba091b7776f7bddb6f5e8247ddddd776db,0xeeeedef7beeeeb7c4f13c3997c470dc3,0x1046608edb770482db704645009220af7a581fb769b0230,0x8184e011a024204937804951699608d412582430498c1269ed2de7001cf01188236,0x412244b9049c093d8250d3b48237048a092012882522d32328992dd,0xe10232c5157568180d2ddd047008fb776b8246dddd3232,0x1282049409475eb6deeeeeeb6db6dee8181d,0x74b77777411d0240dddddddb8247dddd2322228,0x824d804a57bdee444444457bdef6ccb665b1bc,0x8253e38e37777773412a5b2d98de6665ad6dcd,0xeeee666025560959e8257ddddbbbbddddb825804b37d,0x1ddde2c08cf3012d46401f4a412d9ec025c89e2d1c65b2d6,0x1804696b4444666360977164cdd3cc04bc097f32f78c,0x33969c804c19990098411842c3e33b6046b99db60262ed8024f6ddb60263,0xe66666026478c13280498c016202c70cf73772f802c738c,0x732338cc86f389c89e383ddcbe467c640236,0x39911111339980998118c2c3164035b998d8267c8ccd,0x1ddc33c016397b5acb20237b59645956459012e6665ad8b28268c,0xe600b104d2b280b101636b65b38c904d5704c7194826bceda6d6b5a9,0xdb4f73411c6eeee66e6eee9826cc33c3333c,0xe0260cccc04d1809ac0ff4e4e4e1026dc04dc408c8b770137e55aa,0x104e009c54edc37c3b636ecc9bcccccb6663,0xb79ba599704e5997bb6ddee09cf87c37c3cc,0x413a3e013ab04ecdf119918f86dbe382dd2bdef7,0x2fe1b78c9b03ffd88136902776db77bf1604720955f1c3,0xb04f17609dd822f6063787c36db6e2624130826604dc408bdb,0x2f8e386cb74968279b827abdd6a9b04e8db77bdc139b,0x58256045ef40c7696eeb0475bbbab28257d59774ca0132c02698,0x3ce39ee9111111136db6deedef7bdef7,0x1bf0f87c38007ae1b6c11dbc64db78e013dc027c,0x1823d2dd2bdef76de4025c82bddbc609f5bc,0x2f013f6027fccdddc23ccb8280ccbdde36f193,0x178db0503999976f3322001ec023cccc888888,0x61b0505987ba77805060a1222f7805038098e3220142c40286,0x18050e0a22161999110d8289cc3dd3b828a8bdad008f6d6,0x1b4444465ad100a2c14642c377774f740d76eeee823e,0xeee6eeeeeeee99911828d333333338c2c,0x18050b91809a232301471028f2ab4ab955a0a40148d5ac0d7f0f87c3,0x8292c6db047ec12ab26e3230143828b051c40a4db65ba57,0x105297052b7bdeed82936dbbdee0a5982768cc80526db2d,0x3a57bdeefe1b609599360a20146028f20526db6ef7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_4 : List (List Nat) := maskRows q41W [0,11,1,3,5,2,27,12,90] [4693543,101439,90671,5431,5935,101687,90919,439,3879,5927,223,9311,13919,8287,12383,12895,3663,196191,17503,5215,5711,52319,195167,16063,15935,41535,7343,7215,14011,12987,3759,5311,5807,196669,60983]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_4 : LevelN true q41T 7 q41d7_4 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x1dd0361bbbba5bbbbbbac1206e8257dddddd232,0x4889b6e0132c0269bdef7ddd222222226db,0xb6ddef7bf0df1933967c36df1c029723d2,0xee92dbdd6bb36f0129b6dbcccccb36db,0x3777cddddddb6eeeeeee0254dddddddddd,0x7333330cc88d65dddddd5e66bf3332d996,0x73332d9965e55cad96c6f86f8ccccb32d,0x74af7bdf1e637997c766f31b597639f38,0x91111191b6deedef7beffbbbab28257dddd,0x2651cb0b2ee911136ddef7bb78c129e659b,0x17997ce1be33332cc14c11e96e95ef7bbb3,0xb6de663777b9a0953776d96cb65b2d96c,0x7777776dbbbbbbbbbb99999866446b2af,0x99afcccccccc5e55cb1db2d99999c3e1b,0x71b6dbc7047a5ba57bdeedbccccbb,0xbdcdccccccccccccccccccccdddddd,0xe6eeeeeeeeeeee9991182993333cccccc,0x399569572d04afb1cab2c111111b6ddef7bee81c6,0x1dddddddddddddddd2322226dbbdef7,0x1ddd22226dbe1f0f87000fdc01c96db0482db,0x126a6d4e014d42cd047a5ba57bdeedb54029b8,0x4af76d4c14e36a6a5994b3295bbaa2352ae0a754a,0x6f76a0394db6c9a94db5994a52aedf11c42f,0x15f0090a22214a8886c14f2947ba778053e07f622f78,0x56652cd0a88054110b32f598150c2c3b6576c090fb6edbb6502a2ed8024a94a,0x2b3294a52940a8da982a400930a054ab328cf55baaba81532b8,0x311c44436b32947ba7759a2f110091222214a8,0x15296688598153c2c14b202a85294d82a954295bbaa33502aa,0xaaebd4b20245591645900aca940a6d4a52966501590556a529782ac02b20ab566d,0xeeee9ee81cbddddd048dbbbbbbbaaddd3322,0x4c15719999999c289500a8150a05570a852cc40abcaad2,0x35caad0560b355aa52af7bb77805630b31ee9a94b56def7,0xdef0b56adbdd7af88ba96adbdef76bf87c36db,0xb2778542966599662599b65ba5759ae0acaf7bddb,0x1599b77bf0df10a542ccdb2dd2bdef760731b,0x16d93b82a1054e0abc9666db7777bee81cdddddd2d,0x77777758247ddddddddb91911136dc02a48,0x82acbdef7ddd222222226db6dbbdef7bd6,0xdef7bdeadbdee0acc01f02a5055a0ac2ad59af0a855ef7bdef777,0x177bacd7bdcf4f6eb32cd700770a545eedb59ae0ad2f7,0x9d5bbbab319acd7bafbdef7bd5b7baccb32cd56def7bdd66,0x6f7c8b02b5056d0e60be3012d67007d38b029a056f9998c15c39,0x17399980ae65cb05740aef232015e602bd33d057dba6b415f82c0,0x15bc534f11999187ba6b4160c2df8c8c88cccc8,0x2b028288888888822d222805840b0c8a39c02b58e5,0xc02c48af045100b141634119199804f22322323323,0x991991991119805433333333822e700b1f9c73,0x82c88e715f9481649572ae55c16572d7b5a32223221e3,0x38e66333220163c402cb8c6f267016602cdccc059d0b0,0x320b3e4168399c9954dac0870124025cc0536a99cc058a0560164015a02b0a,0x2a05a2056959b1b11311190a833d2dd22999c,0xe66294a514c75d02c205873253932ac99b4c02b9c,0x20b2481676bd6e1b6db6e08f4b74a1c02ba8,0xacb7bdef04444db8805a37b939e266786db,0x5b6db6db6db9999999999999999,0x66665b6db6db6dbcccccccc5294a,0x65cb6db6db6db6db6dcb99999,0x199999999999996db6db6db6ed96,0x72d996cc5294a]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_5 : List (List Nat) := maskRows q41W [0,1,2,11,3,5,6,10] [23855,34335,22591,16159,7519,31807,31799,11295,6715,4767,14655,10043,7005,2136879,7071,32063,32055,5439,4255,14111,5114415,6303,19519,19511,12351,59167,6493,6559,26975,2143]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_5 : LevelN true q41T 7 q41d7_5 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x16db6e6665b6f333333325cb6db,0x16db6db733333333333332db6db,0x16da94a54b96db6db6db6db6db,0x6666676676666666665eb7adb6db,0xb79998a52959998f1be1f0dbccc9c9,0x398db972db77c2dd25b7bad6c04036db,0x5b6db6db6db6db6d9191114738,0x79def7bbd6f5b6db6d911111115ef7,0x37d22d22ddd2332999cccc5294a29222,0x1c2514917440b48a6672665cb6db7809f5b,0x398c9936a0538da95332f8e29e38a6d9962d,0x3a4b4169a814ea94b55332f266654dcf1333c7cb,0x5fce66602d422f952816aa94a99999999999999,0x1999999c78c816b3205aed4d4f333333314a,0xa9527246464445987998a51a94a9d99d,0xcccccce4ccccccc999118054cccc5294ac,0xe66294a56666481ec9bdef7cc05019997eaf5d4a,0x1053aa52a666672666666666666673332b82d8,0x6fd02d9ba94a566666666294a57360b59b22ddd,0x3cc8e1f3e5e6b2df9dc16c5ef7bbe6db6df32222,0x61b7cbcef726f95df805b407ef8c99cb5a5b93d,0xe9ad05b60b716dad100977014f02ddccccc05bd6b02df805c0b2c5ad6,0x6010f40249b6025fcb647ffc2f05c207f61782e2c059b99996ccc,0x1b666666666665b330171da01727ffacb0bc17282e65f6c,0xdb2d96c5ffc2fcc03fd99911fff0087e0125660260ccc,0x1502e705410a05d199b9b9999933399999900b1ea454,0x4174e602eaccc55485666602ebc502ec05daacccc05dc08c0177e02f0,0xce4dac07ff2d605420bc731bc05e40b8f30167662ca0baf33017982f4,0x2b2ec6c7ffc44444441911c436e016f82e08e77,0xc02f505c9117bc402c7888e5859623963ffd6505e9336e389,0x199b360bdadc714da9e2dba765596da7b60443db024bb76d6,0x104c56b5adfffffeaed940a894a52a6d33320bdff55a789,0x199e2d6b5ad6b5ad6b5ad6b5ad6999999999,0x666666666666d6b5bf05f1fffffea52956b5ad6,0x3655ad65294a03db3c0224e2c08881260264c0546a9999999c9,0x199999798c17c99e82fadd35aa52dcc05f60bf14a5601ee,0xf304460934132f282f7e60be01522cfcf9c2cb1cf9f3eba3e66465cc817db,0x3cdc42cfcb7e6b3de4e4cccf30f330cccd4a3,0xa94a99999c99999d99d99999cccc333,0x982fd35294acccccccc5294a972e73b16663,0xbcc05fc0bfc118e4cc8300ccf8c054e0c07301810303d88d88322,0x270df2c73bf2c5e2222222222221658587283029,0x3369590113ac8093ecb2601adccb62c9ffeb2a964502a85294a999,0x6dc700c11b049d4ac9c71c6527ba6b54a5a0b3e66672565,0x1060b332a060cb2ab278999e0183fc0308f8b601adcb62cbffff0a,0x15295333333333333333333336ccb2ca0c27f,0xfeb2acaa52956cb65b156cc5294ae0114f0093ad208a01280267,0x380aa5533333366ec0c28cf565dd35aa52d99999,0x19955ac0c2d655295936933333333b61e5b14a,0x4d4a54ecceccccccccccccc99999acb6c,0xe594a52ad9965294ab65b264182cc8057999999,0x1c9999597afff02b208a80ac8251cc04d1998a502ab52940560164740563a,0x41866666294a56666294a5662b333983060613cf99f3,0x1222e667cdb061711759f9dfffc115825204d2b282ac59f981580591cf982d1,0xf38e70b2f359fffd67594ba22d2d222222232223,0x90054e8b6766a744585531455d5bd1830d33dd22,0x1d99d33ca9d62baaa830eeba5288c8cfa333333,0x2446664647d1f47d1f5d7553a]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_6 : List (List Nat) := maskRows q41W [0,3,2,1,11,4,5,9] [2079,1505823,1500191,1951,69983,13403,7244575,19039,19031,59735,25887,16607,16479,19935,20959,8415,8287,2975,134735,69151,9759,3012143,2821935,135023,25149231,6229807,1734191,1535023,64964399,135279,135535,67988527,81711,44271,36637487,135791,135983,67053,55593775,98607,44098607]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_6 : LevelN true q41T 7 q41d7_6 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x12061e0c43a200a85a5d75a667d54eaa75550623d57062407bc0f8007423,0x12232204d80a34aa02992ae0ab8ab831305840b0c881697550174f553a06195fa,0x355eaa103142ae55cab8315a95cccf0f34f4cccf0fa,0xe61e666602eaccdeb67672418b17458755c57555,0x2a2c2cd2d2222c2232322e8818be66103189c,0x672730b33309455d5a0c6411969f5d1e64cc831ac,0x831bcc2c5031c063aa03e3809b70157831e2c05920c5330175e66166031fc,0x1766dd9b76c64dd334ce6663e1f0db,0x5b7c71c365ba4b41905c1595eeb557cb5ad7bdef6,0xe0272cb65ffbd7b8321056575e0c8b3332d996ccccccc,0x7332d996ae0c8effacb75f706497b65b2d96c5ffd5d7b,0x3febd6db6dc738e7ca4b2f296e92cadbbacb7,0x106477bdee4c89b595bbdefc53c52f1b6db9,0x2dcce64c11e96e92dbdd6b6de666610318,0xe61165f2f8db6dd2dd2db6db6db,0x5b6db6db6de02b88c2064a44457bdeedb,0x16db6db6db7858597cb91114cb99,0x66666666666666665b6db6db6db,0x5b6db6db6db6db6f333333314a,0xa94d805b6db6db6db6db6db6db8,0x796165232222bdef76db7adeb6db222,0x95ef7b91113045dc304ea0c99b064e4c117303e6db04e609d9b,0xb26ddc19453334be387c36df1c032923d2dd2,0x56deeb417702ff06324db77bf009d1822e6e7015ce402f098cc,0x583000635c53c5319191119699c96e4f74d6832a8,0x56c66664031bccc88586b7b1cf9c16e92cadb,0x1bdef760179b6db05924f9417a03022644b2b6eeef7,0xba5b74b6db6db6db6db6db76c,0x72d9999999998db6db6db6db76c,0x36cb65b08889bb36db6db6db6db,0x16db6de666665b32d9998f5bd6db,0xb6dbb6658888ad96c22222232d222d,0x911111111100532222222222222222222,0x1222228e71ce2bc5722222222af5ebd723283,0xc004f222223e88a11288a2288a228da769992,0x33067a9ab8a66d9965aa52d99992995400ab9,0x19e29e299e2789999a78e29ef99de08d712e5c5d9,0x152bb2db6e1c00806cc9b6cc8d0910a28,0x18a2f7bdf7769a74a48b7748ce66d9965aa,0x54b66664a6648baeb74b753aeb74cfae8ba,0x97401d3a00e86645d75d032b06589d2032deaa7553aafd557a99d,0xffbffff949c1ea696c75d032b06593b3b3333ec,0x73dc8a5726926a26eea19ceecccfb33dc8a,0xab9265092513a4065b3396e29e2972e732df69,0x3de9eff3fdbefd335df572efbd9fabfb3c534f19c7196b7d,0xdbeae5c7d95ff7b396b5b323f882fcbffff82832,0x1288225dffffffffff31fc7cc7c91991806623232,0x244446464646666485045cffe71fc568f93,0x13fccccccccff2065c5f25f25fd6ffe6d4d3dfef7065de,0x171af5b6f5ec1388235c4b9717efdf31e,0x792f7e426ecdf14f14db3272731bef4f7a5b,0x16fed9172e4ecfdbf65b6d80666db6db6db,0xb6db6da1a2227fce3fbdef76b9b5cdb,0x2db6da22222225ef7bd2e974daddfbd9b,0x36b7da6999b5b2d980cbffdfffdf6ef8d10e1b,0x1fffff93f8e48ffffe223fffffc19797fffe5f92e2fff,0x15c667ffffffffffffffe40793f2fff2322322fcbf,0x25f97e02ac8bafffffff9eab75f97e5f25f25ffffff96,0xed3b4fbd93924464645f97f6b15ad6b12d2,0x57ad]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_7 : List (List Nat) := maskRows q41W [1,3,2,0,4,5,22] [1091487,68159,12579487,68287,898614687,4061983,68383,992047,779039,68543,49439,992175,779167,68671,49567,1104189,1210655,992271,1418271,1098783,15152358799,18211871,1114687,49727,49823,1390007,4581439,2561471,751007,1070519,6847,6845,17823,4847,12143,2431,30143,19071,19007,5243,5179,1791,1783,3831,2175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_7 : LevelN true q41T 7 q41d7_7 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x769a772670fffced62b2d5ebd6e5ad6f7ad80cbbf,0xd8ad65f66ddb8a78a5f0f8cca7bf7a69b5a9f82,0x9ae25cb8bb37bf65b6db7fbfc02db664db7e,0x7efdf191a12215ef7beee5b8a78a6d6ce338c,0x73bd34f7a5ba4d72e3ecaf5fd98fe3ffe002f032e4f032f23,0x48cf7488a0a0029911173824428a2288a228,0x288888888868b9111722222222111110066,0x51110888888891113fe71fc568f9444444,0xa27f5bff9e387452e9a266699a6778e1ed9e3,0xbd0661bbbbab5a9eceeeeeeeea21a0331343,0xa21a0098999999c9ddf667b914ae4e29a78c99,0x1cefc71ddb45cb93b37fbd978de66636dfdcd,0xeeee8330dddddddddddddddd6db43444,0x148e71cef7bdf576eaed6db6db4444444,0xa5ef7bf1c52e9a1d134cd3333bc71678de8332,0xeeeeead6a6f76777777774c8c90cbf2,0x48c8199cccccceefb33dc8a572714d3c6534e63,0x2dfd5cb8bb37fbd97998deeeee8332dddddddd,0x7777777748c8909b6e39c73bdef7ddd2,0x122222226db6dbbdef7e3899b3e1be38,0x5e77efdfbe6636dbfb9b46eeeee995147bf,0x3ea3749091b6dbdde4bdf938e38ddddfdb,0x3dbe666294a56ceeeecccccccccccce8332d,0xeeeeeeeeeeee3c6a6a79999c3e1ccb,0xcc11ea6ae299cccc5294a9999732a6f8,0x5be32670b74b1b6abdd4f1bf7b31bc,0x2dbbe6c01e3dff74819a6e90332d7af68dff6fb7,0xee996e917402610bafc8802a1744480cc50881999542,0x1a855cabf45ba65d74445d1174553ae1f7e29a78,0xe534e77e38efc37c12e5c5d9bdfb2f331bdddd,0x7419a6eeeeeeeeeeeeeeeb6da1a222473,0xc73bdef7d5dbabb5b6db6d11111112f7,0xdeee9a61c36d1b87f1f1088897bccc23,0x16dcba419abffbfd066d32c19bf819c27c3faf8c9f8ffbfd,0x31e2edcbb74424d49d9494444067280ceb53537a,0x28008a13676511019da574f791019e033df72257e4a69f88,0x366da25eeecdb6ed6f806768fbf77ddbbdb8,0x69a78fb331de9a7bb68b972766ff7b2ecdb6db,0xdadf7ed819e236db764b25bedbeb6dfd067df419fb,0xb6d1113edfeddb6df626db6db6da3,0x5b6db680cf51112f7bddb6db6db444,0x51b6d80666db6db6db6db6db4d4,0x14d4fc19bc7f7bdeed736d7236db6db444,0x2888897bdef4d34b06814d2c1a083426dbbbe38a692,0x25f37860d0c983446d900907776b36ecdb74d36,0x17c714d3dfb910345bc3068c4ecdb2fdde97c410347,0x1acb66583485009003cb6e29e29fb689fb20d27fb7da7bd3dfe7f,0xdbe9ae5df7b3f57f6697ded596dbe7ed81a52fff8b534d3f78,0x3c4cf16b7db7d5cb8fb3f57834bfbf7b3d903cd6b5adf41a67e0d37f,0x7edaeb7e40addfe5681e7f95bf3f2b7e41a2fcfcdee0d23e56ad5ff20d297834e,0x1f9aff2b56f641a7fc835006a3f20d4be7e7e6ae0d4fe56dc0f42dbad02b775b75b7,0x2b6eb6eb6eb6eb6eb41aa5ee0d217835506acbc1ab8358af5c1ac835abdfe41adaf,0x6e0d72f5c1aedeb835ebfcdd6ad5f5d7d5d7fcaf06be0573e7e6bcd2e88,0x789a6583545036026e1614453114c451144532ba69,0xb998069e0d85bf8f88282feb44456874ba5fcb8f8,0x2d97edddd0dc50eee67e6f05200f5d3f7b82109,0x658355503627f83632]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_8 : List (List Nat) := maskRows q41W [1,0,2,3,8,5,4,10] [5117807,4900687,4908141,2135919,2135917,6095,4276783,2785903,6193775,5128807,1507919,17103,22335,23615,12091,3839039,4263999,4261663,2135103,5279,21567,8511,8503,49463,18719,7885375,7884863,7882527,2139455,9631,79167,79423,49311,20023071,24223,3679,23927,34399,16223,11359,6779,4831,5503,4319,14175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_8 : LevelN true q41T 7 q41d7_8 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x174f19f5fc39eff41ab2be3fd9ede741a1c81e9edffedc1a1ffdb8346,0x7b706c9a9d6ecceffff81a4834cf72035006ca0d601b30367e4e42206c00da01b4836a,0x836b8806d80db41b7036fb376b3a5ba6cfbf7b3f9bc306d856,0x5b6cbf77a5da9a7bdac0d13e7ef706b95460dc3fb534fc77,0x69a69eff10d912f5f6068807aad6b762b5acbfbfc5bb83525f6,0xfc036dfd7db5fc8066d6dfc936c03337f2eef5bd2,0x15cb8bf7ef9069bee4f9b835dbdf93901b014327fb06e0efdb0371,0x1a69b7cdad6f9b5adfffdb2fb471c0372fdb06e7fd34afb2f,0x36eda997f78b0374fe9ed9fde2df83759b534e5ad4f7ef4ae,0x1cfb968b5adfdaddfbdb32df63f06edfe60372ff3fcc,0x77276727fc06e80ddf7dbeccd9d9fd01a6267f57ce4,0xd5ffe403d7f8378fc1b9ffffffffbfffbffe01981ba0379fe37dbefff,0x4d0d3f60d35fffd6ff92b7fc9c71c71c360dc63e638e29,0x6669b7c7c5b77756fcc2d8f98d8de38b5a9b536f8,0xda27e241bd6dbe2974bf9de38dddd5abd7ade38e16b,0x17f2b57ad5fbbbab7e56de1b06f6bc1be42fd06fbbbbb7f9,0x18baf60df9e837fddddbb5af7776ff2befbbbaf8,0xd34f1a7596cfc837b535842c9f16e278f906f8a3d8ddd4,0xa0372807011a7a7b3b1bfe837adcdd07020df7754add3,0x13307040e0c1c253c534f0fe7e2c0df97c6eea2360dce2f7d8,0xec69696bdf9dff76e0dff76e01e8cb778e38e388,0x41a06ef1c4d34cdbe3e2d1a0e17777756d685adc6d6,0xc46f1c581a0dad6b536a6dbb6f8f8b44fc48386db3f8,0x176a6d48387de38ddddb2fb5f77756af5eb78e38b762,0x16fe41a15be2df1bbbbbb65f6bc360e223e3e01c4e838add,0x1ddbd68bd9fc3d0717bbbb7777bbbb7f8ad7dd,0x1dde38e2cddad6b5b7776d6b5b1bcb5ad6d,0x7377773332cecf41c66eeeddddeeeedad6,0xdb77778e38fdbf9ddddffffffbfcff786c1c6e8385,0x77777f071d1fdeb45f7b1eeeefec1c7bbbbbdddd,0x3bbbb7adfde860e233a071af4eb2d587c5b89e01c87e0e39643,0x776374c1c8ee98385d9d8dff741c3038addccd0725aad,0x1ddd80687ba6660e4c1ca5be2df838f0689b1b1b1a5febd,0xe83870717bbf838cdbedf7489b32dde3876a5d36c,0x32e7378e2cded2ed4bd072bbbbbab5ddd2e9,0xdb8e1dad6c997c714bb53bbbab5dde6d9b,0x1dff777fff63634b4b5ebdff6fb732ddd,0x734f4f67737fdff737fd56eeefe0d1bdedd3,0x8396dff7fdff4b4b5ebdff6fb7dd226fde3,0x25bb066684450880d8201ba476a01cbc573333233,0x18233a0e83a0e83a0e822300e99998f31ccb,0xcb6d9221294a5397332db6c99353,0x154cb732e5b6c910b33314a529cb99,0x32db6c993c78d4d5bbbb0db6db2,0xa21403758ab2f7bddb70db6db264e8743,0x1bbb996ecc9499a14220347cccc5294a293,0x33326666741d19998a5295ba601d266f35af7,0x1ad99995bae81cc294a55e40f64ccd6ad5ab66660399eba,0x6b294a54cd6acf7fff74eb5e1ba282a419b52084019a8362,0x1c02ac07b78a78a40ab61efa010881eea28dff7f0734653273f8338,0x3f8363f6678fde35294a3939993fcffcccc33,0x99a94a56e9839b]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_9 : List (List Nat) := maskRows q41W [1,2,8,0,3,5,42,4,6] [26399,100639,54175,4511,4255,30111,18847,5535,140475,51871,81083,4265631,89888287,115447327,19615,11899,6783,6775,14967,9343,43135,8319,12415,351,18551,5247,5239,5727,84591,84527,199743,27263,27247,27199,27183,71263,71199,9831483,89042495,7679551,120383,63057471,75839,9818173,20541]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_9 : LevelN true q41T 7 q41d7_9 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x1eb7777774881bb4039c8d3dfffd073ba0e7b741cf83a0ddc,0xe6e83a10745baa56ee983a3074860e94f634f776777ad,0x346d1b46e6d1aadddddddd3eba3e8d01b46a2e,0x20e988cf7fdfc03a2e2eb77fff41d3a8fa4206720da41d1f5d00743,0x4ccd0ba00e9d761d03a8dd3307520eabae88bb0ec1019d27600da81b5d4,0x8377ec2a570757d857203de07c3a2e8c1c10383ec0c1c98394ec2a7600e5aa557b00759558,0x18f1fa37cb81d683a4e8e8cdff7f406d9fa203ae2dff7f3,0x1075ff83b00699fefffecc033b06dbe02bc07c40af6714da9e1d2db76,0x2dd9d9f133c53dfbd34dad492e5c5d9bdfb20eb89b,0x1fdb6db7efbf7c48857bdeedbfdb6db,0x5feff64c9dddccb77e38a6d4d3c7133c77a69,0xf7b52fe1ba4d72e3ecaf5fd903e5607096b5ad6fecbed6f8,0x20ec3f0763fafb7e0ec41a6ffbfffac1b87be5fcfcc6ee9a123,0x583788bdf63634b5ffa0ecb7fddb83b3ddb807a32dd,0x24657d8d8d8d2d7af68dff6fb7dd3222,0xb665ba46574242222223dd82222442,0x601bcc55915e2b9114111111150541505411039a8,0x16e9a69a7822f9b83b460d0183b52a6960ed9b640eddddb,0x160ee01dcb6ef4b700ed003983ba26e5c2c301ddc2c298a5b,0x1700ed221b800e7f1f10505fd6896e622b403bc077b0b0,0x1a5ba5c53334f1f0d97edddb70c89ccb,0x1826db71c103beacb5b960eff01e003c1e9b068114c83c22,0xb7c2c01e183c48d078a0f19ff6f8078f32c1e47e0f24be1fc3e33e3f,0x6df11ff6e445ff6ff83b5edc1da9103ba07940f2c1e603cd307840e17ade81e700748,0x1889d9fff079e0f401e883d207a7980f501ea83d607af8a07b00f654dd9d2e9,0x1762860f3c9d9ba5d34b6ecdb65fbbd81db3,0x41ed7f6f807b7fd34fc45acd912f5edd81db5ad6fedf00f43f,0x6d6b7c581ee7ebecd917edbf960ee8a1c3de64ff,0x24ff6d83da777f83dd6c1ef03df77776dd9b7676,0x120778c1e1b780f4c9d9b6d97eef67d8ad6640f81b,0x12fdddddb6ecddad6b5ad6b5ad6b5b1bc,0x36b5ad9999999999676b59903dd65fbbbbb,0x1b5ad6b5ad6b5ae4bc9b6ecec5c4f120f509b,0xb767d89903e1d7bad6bbbb5360770fe3fb360f8bff8,0x2ececdd9b7f2c1dc9103bd60f11b07800f549b6d903e3,0x177640f91b207caeeeee9b5a9f8998b534d9b3d,0x3a6b57af5add81dc5ad6b5bfb7c7c581eb7f67f0c1ef7f62,0x6dfd97daf6f8f8b7c03e6f807cff0ddbe0881f45eb7c5db76,0x1ec4dfc83b9b7622b7e0fa6cbed70776d83c007d40f5c881f583ecbd6ad72,0x107bec81f6bbbbbb95626ff6d917cb860f08a1b,0x20f05b65fb6c1ee3b93d7f83e06c1f103e477776db,0xfedfc9911ffffffdfe7fbc360f04c1c29169fe0f223f,0xdeb45cbb1b00cc5bfbfd83db7777664657232bd6,0x7fbf6c0dc69a6df36b59dad6fff07dcbc1f783f0b03f1b307e5fdad6,0x16ec0fcffffffd7afa695f65f60680e403983f4b565af807eb76b0,0x17c47e0fdab2d9f907eeaf907f1603cb6b52e9b7c5a27e241fcff6,0x7e2974bf9fedf07ba6b57af5a0fead6acb7e7e2c0fed7fff16,0x3c4cf16b7c58f74d6fc2f07f8bd7ad5b603cd6b5be01fefe0ffbf,0xafb7cfcfc81e75bf2b7e41f77cfcfc83f5f907eff2b56aff907f6bc1fffcd5fe56ad,0x15a1003e42008402f90807f3f3f3570809f2b40ad815b03d0b7e56fcad5eb57adabadabad,0x1f95bf21017e7e41fbaf080c101d78408081357ab840a08161033e7e4206aff9081cbc2078410f9ab8411,0xfcfcfcad5abeaebeaebfe5784120827f3f357]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_10 : List (List Nat) := maskRows q41W [8,2,1,3,0,5,12,22,28] [255,239,431,8383,12479,3743,18607,5311,5295,5791,33919,34111,10257463,3015711,4719647,275007,200255,155915807,379,15999,15935,41535,7263,7199,34939,3679,18559,5247,5727,63551,4720671,60983,47671,68639,45375,45119,107583,32543,32287,9531,3871,5439,5919,196671,22559]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_10 : LevelN true q41T 7 q41d7_10 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x20d02907691c4d330101541053ff98858403b4a62988807df0105629,0x19e269f99980800105a23e3e23f8fffad1115a1d2e98,0x7e623e3e23ffff8f986db07e11f30e7e67e7e62001e8417,0x1f8b041899f9080ca0833f3f841afe97c67c67c7c03f1b7c040757c7fdb83b5,0x7b703d3f83b5ffb707e5db841bedf7ae8f6663fff01fc83fdc504010838102420e841e,0x152bffc20a041f084010842114404230848109421336ddad4ba5afb5ad6,0x6df2be3e0211ff6f8f8ffffff5ebc1fd536a69b03b6b7cfc582072ff8,0x1084ffd3f16a6d4d34dbe23e2dffebd7d81db580f55ad6b7625f6,0x36f8b58201afb7c0424fd7d9b6c8bf7fb00cc0fcfe7e7e75f3,0x60cb4ffffff907fdfdfe7e42087cfcdc03d0414085111fffffc8427f9f9,0x1a7b607df6f8e2c10a7f06e34bf8e2df842a07e14e5a9b5a999a78c,0x15f6cb03f1b5adfda66d996f88fff06edfe7e0fcb33fcc,0x39fe042908567d6ff9993b3f83d407fbfe7f57c555ff57e07aff,0x210b3f07e7ffffffffe10a4216ff1ff3dffffcc8cbf60ff9fffd6,0x3fdeb7f76dda974db25ce63766dd2ed4b,0x2410bb5eeb5aeee9b5a9c9976b52ed49ee9ad,0x15ebd6db2d6b5ad6b6665ac10bff5f6ffffd65ffffffd,0xf3fe0c88ff6c217fffdeb7f7e5e5fe3ffeb7f0e678,0xccb776db899826f3e2c10c0218c2c3e33e3e33e29,0x1f8a7e33325ce667c4b9610c8219e7c67c7c67c18434df8,0x774d6fc565b4f1c53f1999f187ba6b6b7c2df8cf8f8c,0xe42c2220e22222362021ac0436086f111ce0218472c0438,0x1859e021cc4043a8388333380775010520214c72c043b859e021e0053,0x210f421f00743087e7ca61100d678e71ce39c738e71cf942208442e559c2218444,0x567e5088bcab3b6fe7e66642234844708724e71b733332a,0x3fc7fb131106013fa8dd38999cccc5294a89,0xc75d0436086f33132ac088250b0c99b4c7c582217ffc3d,0x2dc43706013ca374e39fe10ca3fbd68bc14104358,0x2dc5688584cb9f96fe73333e488224294a53e38,0x33334f1c536ccb1ee9adf9504495296ad9f99999f9,0xfcb70fe582d6e650dbe6c99300a6dbe5777f844a,0xb7ca112dddddcb9b376b5ad6b5ad6b5ad699,0xccccccccccccccccd9d99044a65fb5353,0x1b5ad6b5ad6b594a52b333266671bccccc,0x1cccc973f0dfcfc11044c5294a99999999999,0x33324112d9044d6a6a6a52952e61bf93223cc,0x398a529533333333b3333333325d8d96b,0x38f1a9a9e666294a56666376089c113dbf8f8c,0xfc53f14fc6664e4e63769b4845008a2dfc61ee9ad,0x3f1596d3c714bc6de37bbac82293bb5adbf8c,0x71b6dc3870db2d6113df2bbbbb6e1b,0x61c136db86fe4c88e0215472dfe62f0df33,0x804f2200a671ce39deb45cbb1b2d7cac229bbbbb323,0x257232bd6ad772111fe5ccb6a72e5ccccbf9,0x5bfe37f38ebb1ec1804f8999cccc5294a2988,0x1298eba08a811562667271bfc229b8dfdc3200fedb,0x108a0ff77776dc41370c9ccb96dbccc,0x1c22225294a9997c71c534f0ed66f022b32dd,0x2d6b539997332a6e4e4fae8e01df403f6cccc,0x54a52a666766666666666664c027f47d0074cc,0x1cc5294acccc5294acccc]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_11 : List (List Nat) := maskRows q41W [1,0,8,2,3,5,10,6] [6711,4703,49727,14655,10039,2136879,7007,19519,5439,30783,4191,14111,5114415,6239,68415,12351,59167,6495,3743,27039,31647,2207,2079,15007,59551,9375,2719,13367,7250991,8799,70207,15770687,19007,2139183,9311,21521439,25887,40511,2138175,8255,2158127,2655,100411]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_11 : LevelN true q41T 7 q41d7_11 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x3207b26b56ad5b3332b75d04575294a99999999999,0x333333339998116022cf5d045aaca529599999998a,0x2a529b6d9f32ec7bccc027c47fcbcffbf3ac1166b73b807a,0x2dc4732e64116e1c3ad5baeb97956759db76a5d36c,0x2f25ce636ecdb208b8db996ed2c822eeb,0x1dd6b5ddd2ed4e4ce5ad2ed27ba6b57af5b6,0xe5ad99996b045efc22ffffdad96b5ad6b5ad6b5ad6,0x36b5ad6ccccb5b2d6b66666666665ad6b0460,0x36fc230ffffffaf5ebd7dad6b5ad6b2f5ebd7dac118ad336,0x36b5ad96b5b1bb2f08c16b660463ffffffdfe3ffff8,0x13223fff61171fe117822ffffdffac1187ffee01ea223fffffff,0x7f08c73369b03c5b0417b5b2d6b003db5bfb7f655956e389,0xcc84186fe29f8e38e2d49ee9ad5296cda66642327ea,0x3603db3483c7a420c03c608338055a666666666666d98c23298466,0x3a119f74d6a94b7302340469529594fcba6666665e3,0x1b37bbac82353535ae5fcccccbc6da80f7738,0x1808c9cc184f3e7cc235846c8fe3fffffff3e611988cb9846d08d0f9b8,0x1859f96f5ab5e4e7f0793f841acccc3ebf35294a9999,0x6666666676666673330c23375d046e35294acc,0x3999998a5295392e6d6b5b1bccf8f8f8c99,0x3f16b7c67c7c66046f08e1fc6ffffe64470df2c73bd68,0x6f1111111011c7f88fffff94237b976a5d369999,0xccccccd9b6a76766c82396bdd6b5a9d36,0x69b5a6d6b5a666666ced608e6611d37fdd35aa52d,0x33333336b0475fd4a55a6d36b5ad6b5ad6b5ad6,0xdad69999d9999999999999308e9f9fffdad6,0xd94a52ad6b594a52ad6b5bffc17c7fccff208ec5f98474,0x1fdb08ebfff7adfdffe7fffcf9fffc7ffff57fce3fd38,0x306666670014cfac08ee78a08f06a38308f26610f421f1847a3,0x1e5308f66b39103ca083fff5a11f088c23c9f5d7401d3aeba9d933,0x1ceaa62baaaa8e37f33009e70013cfac08fa78a08fc6a22,0x488ccc23fef41200240f5d7fd8faeb667a33ca9d62baaa8482,0x3d74a50074eba0746660f2c21075d1843d087dd1847fa9d54eaabd557aeba,0x1e82418484e803a0074eb7aebaec610f421f004feaa7553aaa8485eaaa12180f781f000a9d803cc,0x20f37b00842108aa042bec2a554243f6155086c10dfa08a81157aa9d54eaabd557aa81220244d4,0x3550914122eab5024654aaf40e90f323feb4246ff811ebacc3ccccc,0x7276424775d048fc3aae2baaaa8e37fcc3cfcea1d43,0x71550d50678787530f30b01e78423fc1ea7e1240b022084883,0x10922124ba3e82498494c9c9cc092b999812554125824babf09300ff7f3eba,0x27993321267024d660495c5049b0938a03e380f402126015eff02210489ccc,0x424ae6049dcb5b2d6b5ad6b5ad6b5ad6b5b3332d6,0xdad99999999996b5adf849effffff5ebd7afb5ad6,0xdad6b2f5ebd7b7678f32cecc24fdacdb6db,0x6edfffffffffffce3fe5e5ff94cb4ff00bcddffac127bf,0x7fb807afff227ffeeaf57adfb6db6ed65f6e2678,0x34b74d36b527ba6b57af5a1243ff9fdc849126c25042c29,0xf14f0db886e5b99cc9830925b1ba6b6b42d,0xb7999991812821616767c36fe2cc2503092a4db,0x16dbbb6fe7f6fe422093e586f99327fbfdb,0xb7760179ddddb6fe3f6fe02489437caff6db,0x2dfc327b7776dbfdbf9ffffff3223bfcff7,0x61be5ffe3e3f30924441284ef5a2ffbf865d8d96bbb,0xdd9911dfe3fbdc8cadf1603e5607f56b5ad6fecbf89,0xcf16a69b5a97f16ec549ee9ad5ebd6dbe024c7e128bf5f69,0x7e32cfe024cd3c53c46447c65a66d38e4f74d6d6,0x30b633332024d6642c0251b093f66dbb76278db77,0x5b798dfe12881ff7f1cf9c1969fffb77ad5aed83da,0x1084ff3f2110825272f2846308dfffe45fb7fd5eaf5ab5b8b37c59b,0xdad6b5ad6b5ad6b5b1bcb5ad6ccccccccc,0x39676b59904a565fbbbbbb5ad6b5ad6b92f2]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_12 : List (List Nat) := maskRows q41W [0,1,2,3,4,5,10,8,86,91] [276623,112847,551119,217295,14543,323791,39119,39055,278735,324815,180431,201935,325839,11390013,551967,314463,281919,281663,553023,554303,63791,17711,13629,18751,18749,16703,25919,7455,35135,10559,351,13887,19007,16951,26167,283199,282687,555583,7711,35383,10807,607,11123771,15383611,23051323]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_12 : LevelN true q41T 7 q41d7_12 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x16dd9bb5ad6b5ad6b5ad6b63799999996,0x36b5b3330bb1b2d7676777776b5ad725e56,0x36b59bfc252b7f80667cdc3200b6dbfdddddbe52,0x49b6ff7722fc88888ca0a0b4c8bf222,0x30504f5fe5057282222232fc888216404a68d,0x48e0ccfffcc2539ff73ac12a0cee01e8e0fffc2549d633,0xc16911c4191199807400e8612a8ffbd63bc141043c3,0x9ac0c2559f2984ac359c88c8e088888cb9c11110053,0x93d7f9415ca08a34c8c8b5b22095a5f956,0x95c8a08a20821e14111046b8228282828228,0x12880878013cb488bb1904ae2e52ae55c88a0882144042d8e5,0x18095f15e021a917308b71cc23640471e71ce2bf2904a42ae55cab84b0,0x3cb5c88888cc0279804f009e7ca7fdceb04b133b807a22328,0x247d111fff99c184b2830966670666017802f115ceb04b4,0x133b807a3fcbf322220953f9104b509565045cc88bf22,0x244444f5995cab11c1fe7070667ffe457,0x358ee4506707f9917e45f84b622fc0331732822d,0xb6446558ae45ca444445f9171c4cb9998,0x4a5ccca9bddddd9ddddddddddddddd,0x3babb7576cccccccccccc99911ff9998a,0x54a56666294a566666eec6eeeeec763ddd,0x3a64d991a122136dfbe63dc97bf26efc47d,0xf7eda8e28edbe3efc71f69e29fb4c7de3bf1dc25bac6d3690970b1,0x7efdfb58d72efbd9fb5bb3c534f1f6296e9fbf7eae5c7d9f9,0x7ef663e3ec447cfd8585bef78a385928e38a698612e5bd,0x1d6e184ba6e8de387ac25dbd77e38a69ef451de28,0xc51bb47cd1445012f228a37e7e5ba378e28f971c4ae,0x5f0e5c5efc470dba1ddc3826dd1c69d6,0x1bccbf98097a4b06f8f97c710c825f56bbf999bddb,0x1f9776dcf7fab276d471400493deda8e34e7bc2c9404bfdd,0x1d8d9dd5cbb777f99edfc12de3dc81302393777628d,0x346d1bba6661304261404bd8097f6a4261c77eff2e8e3e6b5e9c,0xdb28e2d6eff5fceeec6f63ddd24426dbf04b88,0x7dc97bf26eeec16bda36fa64deefdb45a9c,0x4f6dc5becda90989a75afdb7c77efc7de3ec7dfbf6d6098ab1,0x42637d098eb1e3ef1c7dfa1323efde2d6e38b7db04c9b45acb25bbf7,0x6202657e132ff5ebf8b4d6bfdfbf78a78a623efd8efdc039f78,0x3c71c47735cb8fb315826644767b31f7ec44568099a133a1616,0xf16e234fecfdd06f5bbbbbbba6133ccccccc26284ca8,0x33121340268f6feffdbbc81348269f23b71c77ee1352c1337e4268159b,0x5daddfbb77bf1f5f01357ed9f1dfbf0b9fc77ee133be84d12,0x3f7bf76dfdbefceeeeee9904c709971f31cf74bc5e,0xb6fcfdbbc97bf270f86e1b86bc26b42f823d,0x25ba57badbb6e20af76f809aec0adb7c70dc3,0x2bc26c04d95e45bba13688ee0d22e056d6def760dee1b6136caf7,0x2df0b785b0bd7c2f6c26e2f5ebf74eebfe426eaf5f7bc2f,0x2bd7c42f09bd0b0]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_13 : List (List Nat) := maskRows q41W [1,0,3,5,2,19,4,46,16] [8399,12495,13007,3783,201423,278223,17615,5327,5831,121039,164047,141855,58431,26419263,10255423,3013687,54847,6975,9535,8511,8507,12607,13115,9791,3895,17723,5439,5435,5943,15999,7698495,88703,67199,7690359,7681135,13423,7671415,4269181,278623,29311,29309,20079,4273787,90742879,109151]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_13 : LevelN true q41T 7 q41d7_13 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0xf6c0df3b6edb8edb85bc2d09be056e17c2f5ebc270004909c2c26cb09c401262027184e4,0x109ca67a012774eff3f37e16ade17af86c273476c7ba77f9,0x62f10be217c404e709d10b0e17ad02b6b57f1c2fed97b613a57af,0x15ebf775799dfe57dd645ebd7af5f0bc27555c275d5c2762fdddd,0x7777741beeeeeeeeeeeeeeee9991184ed333,0x13333382209b7013820275404ee8ab4277904f02ab4ab955a13c427955b7,0x7e54ae2fc2de16fc815bbdc27755b7bc5ef7bdeed6bf9baf,0x7e5784f33f93d3df9dbc70b56f17bad6eebc27a42f3dd,0x2717bc5ef1178bdef7bddafe1f0db5e13d617af,0x109ce13bc97b6cb74aebee056d6def76d7b6ef7e1b,0x78809ec136617b6cb74af75b760df9b09bc13a027812f6db,0x17777beeeee837fdddddddddddddddd232,0x4889b6e0271404ebbdef7ddd222222226db,0x16dbbdef7bfcf0b785a138c27604f1ab7e6f1f3013def7bdef7,0x6ed6bbdd7def73d3dbafe17ad02b6b6fc70bc27c2f85b7,0x5b6bee056ef75ebf775799afbdd784e45e13caadbdef7baf,0x1bdd84b96dbe38e386dbdddd6db6dbb04f9,0x427d5b427deeeeadbdd6b6debdddd6dbdddd,0x6d7b2ddddd6dc04b96dc04baa6968dd34f1c04fc8,0x612f76ed684bddb09f3c7c84fda4f62909f413fb4f68d,0x535027deeeea222426ea04ff4aedc5b8e29a6d7,0x2c25dd34b6d1bb04fe09fe8db77b714d01402d485013d8,0x69e2c140a90a07a7596fc85040a0a0243bf1f360a0dc527b4516b76c00f78,0xf6dc0507a28edbb68007b000f6d60a10012428485020a1401278edb8e2001e850b0a18012738,0x200f78a638b5b8e2c00f6c1436d6b5a8a2d6592dffeb22f8b050e,0x1fc287ff65f1111111012f29a6d68888a6986e238,0xf1c44560a21110141202834444051188ad01448289c2c34f68d,0x7fdddf6f6fbbba666145028a9985080a1d1db85118edc28b051744d,0xef6e1461fcf1df8eedbb326c28cd82895828b159b76b3,0x2ecdb77b5e9e29e3bf7b3e3bf7e028d0502b3e1be38,0x17f2dbf964db0a0a144fe428b97cb6dbbbbdf68d2,0xebdddf6fcee99050a0a1f11ba88db7bb7bfdc,0x3c5b8b04d601a014029e0f669a5f04146eb2d9f909aea0121c5b8b04d8,0xaa9e38a69e29e34eb2dfb813654140a41a3c9051b2d0a395e425f04da,0x5402426b4deb5eb851c5b3581a4280afdef799ad7be56be5fa,0x1bd655eb015bbad52dbd6bdef7ad7ad70a3b5ef7dede77b7d,0x140a3b56c84bd09b6a01216cb5c282c5b8a78a638fbc45a3fa7bf7,0x34f7e38ee6b971f661784dd5ebfb3d9b7cc7fc534f14f01372a96,0x623fef4d34f7b534c45a23bf7fff85f16b5acbe3f,0x18b46645added6efffbdfd521784dd5ebea9548b5ad16,0x36b597c5a3fb568ffe7b84deaa7cbad3dfef0141fb6f90a3c0127e78,0x69f9a69e38efdf8a6669e3efde0d72e3ecfcfcf67b6f9f9f9f9,0x1edbe7e428f8049f9f9]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_14 : List (List Nat) := maskRows q41W [1,0,3,4,2,5,19,17,61,113] [46022775,5980255,21631,9388127,46874719,138367,20482171,20457595,328767,49279,21306463,21310559,8287,8285,5998687,8526943,117887,53359,8679543,30847,329791,14623,91173951,11208735,330943,330815,45471,45343,27055,26927,703,7583,11677,109759,133279,182847,182335,558143,153119,152607,16959,7711,10815,11807,559135]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_14 : LevelN true q41T 7 q41d7_14 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x31c7db76d33f2137d41483f098bed9d0a3e1381414237b70a43ff14f1484c6,0x38138554f01424f4263fb7e77e42712ce142b7e4d3ef8e6428f04e55050c,0x4c2906f14f1484e602414f1596ac33e6c139ea8f3efc84e8024bc536a78,0x7e69592d6f9b5acbf899e29efde9efc71dcd72e3ecaf5fd9,0x8522ffe7fe29e290993dc274aa9e02869ee85229dedf4024c84bf0995e09d4a,0x81590a1c148f7e7dbf3a86132fc13aeae143c82927441494b74c82935744,0x12e8826091104cf2a8455c2769157020040e089090c828a1572,0x6088048052720a5055cab9118529323230a546464402420295852c,0x852d0a5d5c29785300a635c2991199199184c22323233233233,0x918383230a2a4664614cc8ce0290c052380a6915eb85350a6d5f7b7d,0xf826878277d5fb7d0a2c149c29bd5bbeff7b7d0a7101347c13c009f05170a51c4f1404d4,0xf709eaae290a32cf6f6be656b5bbdaddefef7f54baf02b77,0x15b545b7b5ad7b5ad6b8537fef774f1f57be278a026ae04f6,0x15714851a0a70cf78a29a697c714d3c4f1c4f7fbf7ba22e,0x15cba843ecdefd97436d1ba12f76c8ca8244,0x14244434340a72944225089da40a7495d2ba65bef7,0x2e9fb60a749b4ed2e1b87087a9ab92df1f165b7,0x6eb5b71097bb601cdf0d2029dde6429e2470f8a78,0x34c386da53c714cf1c4f7fbf7bc21ae45cb93b37,0x37ecb7097bb7416c053daf4053ce8a823244424d,0x1d89494434344340044898814fb1495d55ae14eeb853d,0xad0a7e1503abd6bdef7bdef582a0cde42a157bdef7cb8543cbd7,0x8544bdfa0201755eb2a97c3480a82b64039c8545471fea40542,0x6bd01517ada1eeb69bbb4430a7f774346e8444,0x30ef74602418546779b7def4bfb640a7c150d68546d00e74d34b,0x3badc344ddd0a78876f8f8b2d0a8170a897bad5ac039c3,0xb615152f76c0fa5ace9b7dee151ffb5368403e9609f96b5b8,0x1fbc53c536fed6b7db536a7bd3dec1523fb7d972c2a4ff6,0x7edbefdb7d335df572efbd9fabfb3c534f16b671c67db7d,0xae5c7d95ff7b3168b7f6b5a3f8fe20a0ff2fe23f,0x7f8ede28445c88901529121102a2fe151e3f80a9715d13f,0xfe153208c8c8cc8fb724422323232344433,0xa218022333333338440a8bf854d8fe02a7457fd02a7a574,0x1ae9fd5ffaf3674d82a6fad684d8dff7f8888fff8,0x1ede288335c8b972224eecf82a447b902a8472224054a4,0x29ffe1546300bc4c0552876fbdc2a7fadaf5eb86dc0066,0xb46db843d4dd46f7761f82a4c7b92f7e48,0x51111b71fff7ba399999923232442cc,0x398a52952ba6574cccccccccccc99a218022,0x1cccc5294acccc5294acccc]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_15 : List (List Nat) := maskRows q41W [1,0,2,4,3,5,61,83,6,32] [312683551,16735,21631,9388127,242751,110772255,56415,138367,20556847,20580383,52567,8543,8287,243999,243743,59743,10591,109855,30847,403519,8652831,91171871,560159,561183,313535519,51383,18623,219327,219199,331839,404671,101535,101407,16575,25791,415,35007,10431,11423,51767,13887,19007,28207,16943,25135]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_15 : LevelN true q41T 7 q41d7_15 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x3b4300ccdeeb689bbb421bdd7ea39fb92f7e4,0xb6e8a11111bfffbdd1efe1537afc2a9cca71485543,0x1d0aabdadfc0249a05567cd81f5b04fdb71f1c53c536b5bfb53de9,0x1ef6b7c582a9ff3c4f0155bfa6d6a7e0cd77eb971f657afecaf,0xd80fb5ad6df8da769b521537fb5be2d6b7bc1555fc33f83,0xa1a7e96f85f65abd7ad3fcccff3fcce27f9dd3,0x266155fdf7ef8cccff30ab06afeaea8acb680ab35269a699,0x69a6d66d7fdb4cdbbf7a2c13fadfda8fe8ff69a76d6,0x3f0d85593443f8b2d5ebd6c5a3fb7c5adef5be34f7f,0x3fe9696eeeee911119055a0ab675ce0b7482ae157,0x7fd30abb5cbb03344e8fb02dd343430abd5cbb02444,0x492840a9489d221d440abe95d2ba6f47db99ea22e9,0x6571ee9fa8ebdc9475c8461568c8ccfa3344344,0x1e8fa3fcfa3e8bfedff20ab48b93ae9774008910cffa3a,0x3ff54754101f7fcbfedc8d10c8bf2fcbf2fe844ebf,0x7aa3fa3aa3afd02b02574ae9fd5ffae156f7f3e82b0a748158a8,0x2158c2a785604f6fffe9ffd1c4cffeddf22727f57e40ab9f81f8,0x1fc27fffffe8814e82afff42255ffe290aa5215880bc534cb3d0ac9d3,0x6cdf14f14b6ed13f136f80ac69df8efc36dd2f8,0x78e1d28b972766f7ecdedb4d3bf01593e22cd3751b,0x56deeb5d9b0a9e96f8f7acdb4b5edadec7fcff,0x1f6efbdbbe6f92f7e47fb46db0a748c2a37f423,0x511bbdd111110d172222e44444444222,0x122fd1110888888891113fffffe2bc57444,0x144444ffffffddddd9ddddddddddddddd,0x77576eaed9999999999993344300459998a,0x54a56666294a566666eec6eeeeec763ddd,0xe9a222377b9a1a222236dfb9c7b92f7e4,0x1dd86db86dbe38dde38a69f8f8a36f76e8d,0x6f77b4714bd30acb797215991ac3b6f8edb8a23ef70aceb13,0xef6df1db7c7df8e3ed3c53f6958fc47de3bf1dc2b42c65cb0ad2b1,0x3f7efd0ad5f4cd77d5cbbef67ed6ecf14d3c7d8ca69cfbf7eae,0x2b8fb35bef663e23e23e3ec44056bfb0b0a38fba76593bc056c,0xfb4f7777601c2eeeec6d1babb774ccc2b6856edd,0x18440acd0159e02b64056f8ab5102b846eeeeeeee8385dddd,0xeeeeeeeeeee99a1a19802233333333844,0x2159a02b8c057280ae7156857440aea956a574ab42bb0577ab67b6e28eff5640ae3e,0x27b471db69cac9de02b97b77776274f7776368d,0xeeaed5cbb7765127c15a23dc815e239374ccc2b6856e44,0x85798b3ee0cdbe3bf70ad615d3c15ea02bddf2d360af9166fbfd0aebed,0xeeeec763dddd8d4d7ba68688888db7e,0x10ad31ee4bdf90d1111bbdf76cf8e1b6dbdd,0xdbe3e2d47c057dd6dba697bc71bbbb6bdaf7bf16,0xdbefdb77fb963d89b716fbf6ddfecdb4c2bf5c2bfcf16,0x78b45a2dfdadf6cd8580b2c96dd3b5978581b5af799,0x31ff7ef1ff6df1db7c77efc7de2dc5bef6258fc47dfbf6d60b04b1,0x85837f5858458f1f78fbc7dfbf42c2fd33dfbbbf6ff6b7de2d6,0x1e2d6fad8586e27efd9e38fbba7f6b7dbc7c47c47c7d9,0x67ec477ef0b0]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_16 : List (List Nat) := maskRows q41W [1,0,2,4,3,5,32,36,17,72] [25711,105599,105535,97407,7263,34927,10351,11359,51303,13423,367,105583,284783,331887,97391,7247,11343,11273263,6161423,9569295,13855,799,28191,16927,25119,26143,35359,10783,42614967,20498615,42605719,31935,330047,61879,177343,134335,45471,27067,26811,7583,10685,405567,58559,58557,40123]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_16 : LevelN true q41T 7 q41d7_16 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x1e2d6ec56b71c5bed9b0b0f68b5b776c6765f6bac96,0x2b25bbf7fed101623f0b13faf5f6e38b4858abfdfbf7e858be29e29,0x6222888fbf7bb7dfbc71c711dcd72e3ecc560b1911d9,0x3d980aff1f7ec44058d880b1c163e1616e2dc7168d3fbf67e8590,0xe9e8386d0afbbbbbbbbbba61644ccccccce02c140588,0x602c5858d9890b212164902c9a793c9bb5685940b2b56f205960b2fc8edc3,0x786db7dfbbb582cc4582c7056b0b24966ddb752d6b8599,0xdad7bb766dbbdefc37c7d0b35f62cdb4dd4,0x3f6ff6efe1befdda058ffa164d2cdb6fedf41c3ea6b,0x1dddddddd3480b090162639c73dd4444f2791b,0x16fcfcf76f7bdf92f7e47d89b6f8e386dbd,0x777775b6db6c2cdfc7c059cd0b3bbbbb7bdeedb,0x2f5eeeeb6deeeedef7beeeef0f87c38,0xf6270db46e1dbefd0b3d087a9ba97bdeedb,0xc4059f84bddbe02d03ec4df1c370edf7e85a144ddd,0x42d121dc2d1dc2d25ef7bb0710db486d85a50b4c169d2f76f8,0x6dc5a2202cdc47dfb66c2c042c87ba778ac16a222f78,0x216963efd8880b531016382c7c2c3b6f8edbe3338fbc5b8b7dec4b1f8,0x31f7efd593e85aa5885837f585ab58fdfbf42d67d33dfbbbf6ff6b7d,0x3c5adc7d8fad8586fbf7eee9fdadf6f1f11f11f1f7ec7d,0x31015afec2c380b5b6ec565938e3efdb36161e20c0aceee85ae33,0x6f5ab5d640712b2059ccc5900ac859f0b4d1f63e85af02b216c00ac81590b6205642d905b3ddd,0x774f777741c56eeee859dddddddddddd3344,0x985b4333333338440b4f016a42d5405af0b61016d62ad0b248164d2ad4,0xd74ab42db05b7ab7777741c5eeeeea6eeeebdddddd,0x7750d1111b6e02d5c05b1bdef7ddd4444444,0x146db6dbbdef7e1f0de378fbe677843,0x1d4dd4aa5ef546de6665dbdddddddddcd,0xeeeeeeeeeeeeee99a2185b8f7bde3333cc,0x1ccf7bdeccccf7bdeab52ba7bdef6eeee838cdd,0x7777777777777750d1111b6fdef7af7,0xdefbbbef7bc8889ef7bcdb7ef7bdc3e1b,0x30dc3843d4d5c9f85b98fef7bddb71097bb,0xbe02dd300ccdf1c370d137742dda1fe16f02deff70b7d70b7f7,0x1bdeec1c6b70db0acc97bb6d185c077e3fe3f8fff,0xc7ffb6ff0b821708f74fffeffd60b87fff7bc447ffffe,0x3efc2e276c0e3a8a38edb8ff8fc2e280660ae201263f8fffffde0b8cc2deb3,0x2171cf4f4024ec405c80b937ad5afc7fff1fff0d85ca3dd38,0x1edaf5a2f1111fc47fef05cb0b99c7ff8066fffe38ffb6fdb,0x42e69ffbbbf99fffdeb7f7593ffff0ae40567ffe3ff7aaffb,0x7fe1f0dbfc2e747e15d13f0b97fb4dd46effdc2e7def7,0x6fef37fb77bdf86f880ba016f63f69ba8ddef7,0x6ec1c7b6c2e0057540b881733defdb7777b84f9f8e02e8d2cf78,0x1f809f5f1a413ef7768d4d0afa167776be99416eeea27d,0x39c7de316216e78a4f78a1b4a02e95e6502dd80aba02d067416eb8,0x304174eb2d0121f738fbc62c42de0554a78d3acb7ee7416f68e82dd85a2c,0x85d32d0ba95c04805d20b479d05bead7ae17516815fbdef321596f7cb857e0b497,0x37ccbdfa02017bd70b7eaad755eb5ef7bdeb05d5af7bd1d0566,0x10b4f9dbea05d5ab40485b02e05af16e29e298b7f68e3ef1168,0x1ffbd34f7ef1c71c5bb9ae5c7d95ebfb360bad1fd82c077f05c18,0xc7f6b45a23bc5bbf7fff8fc2e1534c5bfb47f168c,0x3916b778b0581b5bbf7ffff7bd1f85c3aa2f5f548b45ad6,0x1fecbed168fed5a3f]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_17 : List (List Nat) := maskRows q41W [1,4,0,2,3,36,5,49,6,15] [8547439,143967,143455,55933,831,21631,11839,56895,138367,20482159,20457583,244831,49279,25919,21310527,285727,8255,8251,35135,10559,117887,53367,30847,562207,406623,315999,315679,378143,96669,14495,15380639,45215,15362263,26839,18847,15346843,927,21727,11935,56479,138463,563487,8607,8351,59807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_17 : LevelN true q41T 7 q41d7_17 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0xd82eb77f05c475a7b60bafdfef0171fd01760024f6c0e43b60ba3c76d4f1485d7a7b6,0xf6ddb0049e3bf1de202ec80499a6690bb40127b6e38fb1f780bb666b8024ae,0x2b8fb35ab7642ee05ddfb6f9990baff85c5e02ef7fd05710b05ed9d0bb3bdb85df,0x3ffc0583ced05c6e293dfc2c27b79e85dadf934fbee82e39cc85d83,0x10bbdbf0161b2a05caacb561815afe3c172de7db782e6716a69a564e389,0x19e3bd34f7eeb271c716ee7fae5cb82f019f657afecac96592d6,0x36fed680bc3f85e2fd7dac161fbf82e6f149ee85e1d9e82b9015990b11e,0x1edf402481590bc7a178b7df8589f7cea1eeeee8391ddddd3dd,0x1ddddddddddd5dbabb6113a8ea3a8ea3a33,0x510c01119999999d440bc8956a574ab42f2d4ab502f30539424,0xf4815b511102c885b444a816e12ba570bce5ba6817a2b90393243,0x284908802402f4a05ea4ae95d0cc2f5919a19a1856e433,0x14334343230bd864688024202f685ee0bde17c2b85f10be417ceb85f4233,0x48c1ca11919191c05df80bc7017d62bd70bec17debd40ae8158c2c9782f485f8,0x356fe17e602f205750b27e0bd5215eb89e019b0598efe0b9dc52cf6f6be6057b,0xdaddef60b336b77ef7bfbdebfe173ea8bef54bdaf6b5af6,0x37b05f8fef790af9c4f160b359d05d0e290bf2cf6666665b,0x16db6db6db6e574cae99999999999,0x1997adbdcccc5294a6db6dbcccc76,0x2df0f8a78a6d6fb4f7a7b85fa26dcb96dbfb62,0x15cbbef67edfb336b50e9822dd224d25cb8cbfd9,0x677c17e8bdc95cb9088a3b722a0a82222222fff2,0x1fc8b53488888c8bffe4a48b7dbefcb90bf,0x7934b7f4ddfffd32fcb77dedd224432328,0x12a088a82a0a82a08c8a82424a0a8244322,0xd1253141685fbaf2542244c919191161518a,0x950a2a0909282a0b748a6f35ab5eb85fb5b370bf97,0xdeb4cdef7cbd6cad7eaeabd655eb5ef7bd6bd6b85fd,0xd7bde777fff502fed792a1eeec6d0f5b2ddd,0x1a02fe5db86db4743bba11d0eee8424bdff,0xcc951bfff4f14f14f00558f7f7fba37f34fcff99,0x60cfdf7ef8cccd557fd47f9fe67f9fe7ba617fa9,0xf14f14f1596d0445d6a6911111911747d1ae9,0x2ba75137c547b90a8e43dd3ff42ffd732e88cfa2,0x247d816e990600ae89d8174444750bb02ae55c8bb02,0xa1276055ca82e8ff2fca8]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_18 : List (List Nat) := maskRows q41W [0,4,2,1,3,5,16] [891372447,5328703,70591,70687,39404959,70847,39511455,70975,785055,50975,33014687,71103,876575,4079,35903,36031,1887,1386935,22152887,1388911,1066735,1392063,12015,71231,17247,11375,71359,8159,16879,21311,5727,3451,1919415,1067375,1924543,1918431,2025527,6285375,15550527,2815,1173599,7135,9054317,2025519,747599]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_18 : LevelN true q41T 7 q41d7_18 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x1ff77dfe8601a0bc057a99a5f1481600c02cf6678a78a5b,0x33c4f1333333df33bc11ae25cb8bb2a5765bdd,0x777677777777777777777576eaed9999,0xcccccccc999118602f7bde5294af7bde5294a,0x3ef7bdbbb1bbbbbb1d8f7774c888bde323,0x284884db7ef7bdc97bf26ef14d3c378e9cc,0xd24b971766f7ecbcc798deeec6f63ddd2442,0x2db7ef7bdc97bf26eeec7b4c888bdedde29,0x78a5e373c713df33bc21ae45cb93b37bf65bcc,0x72edee6eeeeeeea21a1a21a0603c9c9dd,0x1f7bdef7b912bf26eeee8395dddddddddddddd,0x775b6d0d1113def7af7bdf576eaedf7bde,0x16dbf7bde4444f7bdedddd3232c99cdd,0xfbdef72157e4dcdddf6eee917bcf38a78a5b,0x17c3e33278e269cca7e08d712e5c5d9bdfb2d954,0x1e8aa16e9954ae445d15424422a855cab95422,0x12a8450547c0500f8cce3ef1f68f88fbf7ef7ef4501813e8156c,0x342c78fbc71f63efd0c0bf7ef14f14c44440073ef1c71c477,0x9ae5c7d98ac181a23b3d988ad10b0e28a69a68e1d34b9,0xd34cf7e38ee742e5cba833ecd15bb345014068a28a28ad40607,0x10c11400ab333a0e8232a0e8223015a666667451140609,0x688a280c14182c306060d4a108abd0183a88a698a63228cc88,0xba69a5e647dfb110182622b4437111158307c40610,0x10c230b0999a1cccaa69a667328a0305514295400ab76,0x40ab77b06070c17e0c241843be06136ed60c101833c184629a643025830694c0614,0x2ae31f199dfbbe25cf1c3c6de32c9c9cc,0x2db6d9227d57dba9e37c3e29e29c6de3,0x24dd334ce66652e96db6fbf7e1f1dc972e2,0x3d9f9b8615bdfb3d978db26de3cddccc9c9dd,0xb6db64848daaf753f86f87c7d78cbbf7,0x18fb4177eedb6f8e1f1f6ee8e29e296e298a68,0x4a99a65befc71dc972e2ecdefd97436c9b743,0x1a0ca8a2288a375b6db24246ef7bdf8cc,0x78ccc02adc6671c6666660502f8cc58fc67dcccc0c2cb1,0xfd016399c6714f14e050300e798185c039d334ce6666568a69,0x8073ee18638e38cee6b971f66b56ece06190c34186f30cce8cc2c,0x1ccddccca030e4e4e4980ad3c3333c0c3a1879284c2,0x2aa030fab32b56ccbe660620ad99958310ce4e4e6656,0x6b5eb5eb56cbe560c45d755955ab2b29a69ccf9c8ccc,0x1cccc80c39958310e666050400e798188c039b606db0312560c4b5831360627,0x43140629cef8ecec1867c1876b5c28286270c554b9a69820c3d596cfc862b,0x2a0c59fee9f830b73fff0c355af410628e618a9d1960a0d6b5ad6c,0x1a69b53fdbbfdb77b58316afb7d0c5d818bffb667e18c33317b,0xd3f5cf1f218c5418c8bbfd73c0633f06347486354e29c0c5d3dfeb,0x69a59efdf6ffe0c5fcccb7fdff30fff7befbde33,0x73d9f43184e4e4eefbe8632fbf431a9ac7df7ef8fe9fd57d,0x6aeacb76df1996b51f19f732d6cc0c6d818dd63c671c67d,0x80b1cccefdf32d6c007b1466445ad6b5a00588638888c,0xdad9818e72161994519814228f7b7373dea031d7bdec,0x1a333de0c779b9bb9400b1]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_19 : List (List Nat) := maskRows q41W [4,0,2,1,3,16,5,6,18] [8953967,10863,51126383,4694063,23437359,12631,10253919,10298463,24687,13135,12975,10655279,204639,57183,56927,23387,23131,415,407,17743,18783,5471,5455,5919,285791,286239,106647,88610335,26302,53951,4287,4159,29887,29871,89263,286879,17583,18623,5311,5295,30367,74911,58991,14489135,25151581]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_19 : LevelN true q41T 7 q41d7_19 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0xf6d60c6c055a8f6019a02ac18f031e81f902adc063ee00ab050902ad9818fc0ab77ef9818e40ab0156,0x40ab063b0c8198d86410c84190c32206450c8c0558323dbb602adea1d14514050aa3ded,0x218df68a288a228f7bdea032406430c2da066f76280c93981433e3de,0x68f83ccccfb999ef7a858863ccfb8799f4058fbd6a69,0xe77a5753dfee65bee67dcb45ad6feddfedbbc2fb7d,0x63fe33ebee19295f78cfafbfdefe8e0325f1c580fd58286dbbf7,0x1f7b33bf7b583267b30326d83277ad60c9feaa552cbed6b4716,0x1cb064db5b3bf7b65ad6b45bfb5ad0bc3282f5f199f8651,0x73317c7fbef6efa8015fecf064ef7f47ffe66050effde,0x3ef50194b28cfc328e6651fd5f7deddf51ef78327fbfa3f,0x347e143fff7a8a23ff7bfabbf98ca61807375af14e06538,0x360ca91fd38e9cb01bd03f601ce2200db86550cad0195e3800e74d219638e29,0x199a623bb7dcd72e3ecd6add903f601ce222032c865aad5832dc065c,0x432ec4401fd5b0b6216ad8007f1445111142d5b15a032aaf8,0x206800dcc42f0ca11110b56f6603124062d88880cbd11596865f0cc10b0,0xc01fd5b0b401fc05105b0b401faf5abd6c06615b0b401fc06625b0b401fc060f,0x1ad0b306255eb3063885e19420331c4066488acb56af0ccb5833306675f019a160b0,0x219a62b56ad597ac17c2facbc33542c2161b9bedf6444601fe,0xe67f9dbc51986b971ff9088196663777279203358663,0x188e4e4ff2033646464666666606518c8cc0cdb007fbf,0x733203377f1ff6f01447f8ffb7ccfffcc8fe3f885dfae,0x1fe0329c0657c034206ea30328c066f0cbd1570ce101824338c06720ce7819d033ac606768,0x86778abe06780cf219e833de55c33e067dabe55f2af9dfbdb2d6b5ad60a256,0x7fb5ac19f9b766c32faf0ccabd7e5ad60c2199f8678ccc5f6,0x1ec56b067ffdda2970f80d015aa91819e7b147f4c701a05c7dc,0xbb66776199aa9f7e867ab7620d041a0c34201bd0b1ff73ee5ac07ffbf7c03ff6,0xdbb17620a27d88342f62b59b0cc158333d60d0c1844313866d0d0e19ec3440689ad58345068bd8d,0x3edf447ffc0066888a228fff3443886dc065b0cb9e,0x637763dc91583344472724406098880c51018be22b47ff867f,0x10d15c53c533334d3333ddbef419aea172e3eca95d99,0x666655400ab99999933333333cccc5294a9,0x15d32ba6666666666664ccccc3466666294a,0xab33314a52b333266666667f99999999,0x666668ffaffb7ffb7ff33314a52a80c15d51d068dcccc,0x2a52959998a52959999b47bdea377ffce844,0x14a0cf9b747b77dc9456e4a3ffe8a280c15451473e7456,0x1a3fff4f7fff43476eefbdb46eee9868f30d201a44ccff,0x2661a48e8a2280cdd1406930d2845bb406953dfc0568671e834b27834b8698,0x14fd3fdf0699ebffc34d069bab868fec0cc34e069d3e8fa0ce5d069e0d3fd806a0d,0x3a661a8435175d8741a8c35206a50401d8185140a2a7d81542a952a514063a0ca419b3b0,0x4339f5d875d8068d0d4c1a9c3547601aa53b04ec03551157ec0355d70d21edffc7d0674,0x1cd3d3330d2266741d1ef69ed1ef1869c333a3de,0x18a033ac519e0d581a674f74e80d5bbef6ef8f3de0d5de33,0x4f30fff7bde30d3a679f8676ccfeafbd7bde3dfcff,0x2b974f532bba44a3dbbee4a3ae433333e8ff3eba,0x4fa30d27fe66fb7c145bff7bde0d5fe0c161a9b3d9f8678ccf00b8,0x3e2f7913fabefe61ac033ce06b140171a9bfffb946a7fbe,0xf833d67835906b3d02bc1ad3435a86990d6d81adf035c7bda8164f7434a015e0402057828b815e,0x7def7830606a70cda057833d815e02bc0579100af015e0d72080bb7df6fbffc88fa3,0x7a0c1a1a5834f06a80d531313fffeddf7206ba0d761af035e86bee4e40d621ac835f86c0d4,0x3ef793513a0d828866933089e4ddd4f72574e4,0x25db976e884888881a7d035522206b34af960a336e338b77,0x7bfbc184b3bf7cb5ad9e02ad81b0bd8dd9e7acbdffbe,0x1df326fde0d85e0c16419ffff3f3f7bde446ddef7,0x176a690d625dfbd9fcdecdb77]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_20 : List (List Nat) := maskRows q41W [1,4,0,2,3,5,9,16,10,58] [103583,639,635,149627,479,140525,30959,30895,33007,463,287295,574527,410175,77367,76855,799,575551,410655,216477,39071,576575,577567,381215,332863,225778719,271647,578623,6345759,579615,6346783,80111671,80106559,80101663,80093215,80092255,580671,581663,384287,411711,333855,234607,234783,582719,6282271,583711]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_20 : LevelN true q41T 7 q41d7_20 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x5fedfbcfdef32fbe8fbf6832f36dbddf3,0x2489f6ff6ff697c53ddf70d87546c3627f6a69fbde95d4f7,0x2daffa0816d6b5be86b2ffbfd7dc362affb6b3a696eff5b,0x7bb7ddb766dd8359a7fbadefbde0d88ececf8,0x787f1dfbbfac83417d0d685f5b6058302cd3b06b60d8cc363fb338,0x738e3028d0160cc0d90058330309e66606c90d6f99dfbe4666606ca,0x10d9602c4058e43b058f61ae37e5e86ca0c2def6b7bafe5937e,0xf8306130c541a2be7de44f96ddddef201cddab2df980d981b378,0x34d3c4453334f7fbf7b9ae5c7d9f98ecc447cc442c29,0x2e2820d9d596cfc86cf50208f9badbad5ab43667cfc86cf0d741b416ad5ff37,0x6e1b47e6bfcad5bd9f90d8bf3f3f2b6e08256dd6815bbadbadbadbadbad,0x6eb6eb6eb430a5ee18ad786310c94bc36906bcaf5c36986d40dabf3f21b597dc361deb86d7,0xdeb86d8bfcdd6ad5f5d7d5d7fcdee0573e7e6bbf9df6f9b8f9,0xc730c1a44b9717efdbbee4f9b86d7bdf93909b0d88efc3,0x1a78a62970db46e69a67bfdfbde10d722e5c9d9,0x6f7ecb7097bb6db6db00ccdb6db6db,0xb6db6db434444fc31a47f7bdeed736b9b,0xb6db6d11111112f7bdf68d2d7fefb68,0xee99514446e91a11a15db6f76f72223,0x774890908a822222a0a822a288a2282224,0x921157a2bd1c53c5332dcf1c4ccf7b5bbc11ae,0x125cb8bb2a57666665bddddd9dddddddddd,0x1ddddddd5dbabb6666666666664cc88ff,0x6d6b594a52ad6b594a52ad6b5b777fdddddd,0x3ff63dddd32fff323424426dbf7fffb92f7e4,0xeef16a69a5f1c4cf167ded6ee4b97176436cdc36d5efd9,0x3d976861b6c9bdddddc9d3ddddcdff73572e,0xeeefe881b6e732792afff26e986dcc2ccc8ddddd,0x1ffb1eeeeffa5af7fdd24426dbf7fffb92f7,0x790cbfff7787c53c536766dd9b9e389ef6b77,0xc21ae45cb93b37bf65bb5a12f76f4f7fddd4,0x1dddddd4dd4434344340dbb1293ba9ff93f,0x7dc895f9377776dbbbbbbbbbbbbbbbadb,0x5a1a2225ad6b5ef7beaedd5dadb6db76,0xdad64444b5ad6dff7777777774c88c8bf,0x3253bbe2ffdc85ff217f9993397bdef7cbf57,0xd7556bab32f7cbe65ebe65efc5b8b0156e293dfff,0x68dff7fdfcc8836f174445d106dc24422015a55cab86df,0x25ba641b82b9039622322222a905bfeffffe02e3fdc,0x1899e29e299a669999999ef99de8335d42e5c7d9,0xa95d9a0055cccccc99999999fbdef294a54ae9,0xcae9999999999999333330dc3ef7bca5295e,0x1f7bca5295ef7bd47ffd1b46ffbfd0019bdea28f7a8,0x1334a110e86f9efbdbc95a8e4f7b8a69e233338,0xc66671c419ae85cb8fb35a3b3999999990b033,0x99fbde333330dc5ef1fbde3333cccccc333,0x27ef7bdef1999e6667bdef66667bdef55c37186e4,0x357f7bde78f1e66606e5efdf2d96efddbcf656c,0x6d6cec59e0dcde8ddfe3fdf7a0cd2110e1be5d,0x63def6ef2568e48fff800cdef447a3def7bc1b9b8a78,0xd2db78dcba69a727be6778435c8b972766f7,0xf65b7999976dbcc42d4d2f7912a206e734,0x9a27481ba3332727def793d5d3dbbe4f6f2257,0x791b6d80666db6dbf7bde6db6db434,0x5113def7af7bdfcbbde5def7bde6dbf7bde4,0x1444f7bde]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_21 : List (List Nat) := maskRows q41W [1,0,2,4,3,5,70,12] [85650495,146239,60091423,72223,27839,23004959,23005983,41631,6218271,103231,8047,3679,2799,146495,22639,16223,5487,2347087,1563423,72479,2143,1505871,2131791,2138223,2132815,146719,9823,55231,55215,147119,83899,44595255,44523327,22204735,3061791,147359,84127,56736055,56663871,56682559,103615,66670111,22719,16287,6184767]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_21 : LevelN true q41T 7 q41d7_21 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x19c0dd3dc3757b22161c534f1194e4ce534f76fb9c2e,0xae5d067d9f98ece66646666642c3de5c1ba8375fbde2,0x3ffe51f3cb1ef7bdef7cfcfcfc820af9ffff7be797def9f92,0x2664666661bb3def7bdef19999199180662222,0x3ef7bdef1191c1172fbdef4568f9f7bdef92f92,0xfbdef65334cc42606e9ee1bb7dbfffa1ba8cfa0dddd06ef3c,0xcce7bdbef6f206f00de3c999fffef7bc1bb6a540de41bcf33de,0x6af57d6f63e79c7bde5de5cbbdef6fbdbc97bf23f9,0x2dfbc1bb49f2fbdef5ded3b4e6661c1f8fd1e,0x1cc801565999de3037a6677eeb6b42dcc2cc8da69d,0x917bde2332cccef99dd6fc92dcccccc222c,0x1cccce29e2974ba7333269a678cce28335d42e,0x2b8fb35a8ece06f5a0055e7dccc0dd39f199901bd037b66671c77,0x7be6665002afe3e2833a0c37b9999c514450881bb48a8,0x10df14573a0a823223a867451da0df3df3037af70df3ee29a78,0x729a72999a786f8225cb975047d9bdfb2f31bc,0x1cc6f1e636de65f1e71c77ef99dfbb743,0x628a21b6c89110c8dbbdef7743a1b32,0x68a375bc02ad999999981beb3338e3bf7cccccc,0x21befb41bf3b41bf437f7a8f47bde80dffea28de5dda28a3def7a8,0x79437e729999e669e9fbdef1f47d7bdef1f47d2e,0x6574d089d6fbdbc9d51c99999987f9fe7f9ffe,0x1f7bc7f9ffe5def2ef66667bdef6666501c03aa3a,0x10ddfef7bd475475ef7bd570e021c0aafef7bdd54a81c0faa81bbea54,0x1a9ba6752a54a950056d4ebaa952a206e74a81bc837991570e0952bd4,0xd4332a85528a2a54a81c17c7ef78cfd9e30e0de33cc,0x777de3a9ef7bc1c1ea17b76a54cccc0e11ef7805c7bde,0x1c4f0709f667bc1be4382e7761b943843f6ef2f2fbde7e0dcde4,0x53de7ebf9fc86f927cbef5d9111100664444444,0xa7bdef111122222070a4444f7bdea2b51f3e5de,0xf977bdef793c8889ef7bc8889ef7bc854070b4,0x124223dd22a0a28a2091088a8af4572a0a82,0x488a8a08a3efd0e19194f73de1f0dc370e3efd,0x21c3208f4b74af7bddb71057bb78fbe77cc,0xe70f86f1bc7047a5ba554bdea8dbcccc,0x6edf0f86e1b8701c360387411e96e95ef7bb,0x16e20af76dc380e1edb6c9b6e0b8e288,0x182bddbfb960e1a03428a383df8a38d30e19dc38755288888,0x622282222d8ec20d0a2211288a2288a2282,0xd254c411419fe84b8a0039dbe3e2cb6b42d84822,0x18ad1002af87c370dc11ea6ae28701c420388def7,0x37846dc5eedb80e1ee29a7e1b776dc322,0x1826fee714f18b10e21c507bc51c53477f0711a38d3b7d,0x179c770e25fc41c21114036080e251da80e2715e222288,0x688a208a3b088fb9dfbe48714486db70dc38,0x1434445c901c562acbdef76dc422225eedfdc,0x1efddcac438ab84]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_22 : List (List Nat) := maskRows q41W [4,2,0,3,1,12,5,30,28] [7455,9579,8559,13167,3887,495,53615,7471,30846,50302,22591,13437,7674943,7674911,7673407,7673403,7674939,161391,29311,29307,123005,160983,133766175,41687,7359,7327,35055,3775,17655,5367,10879,5823,57535,57407,14039,12503,38111,3743,17623,5335,10975,5791,57503,57375,16495]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_22 : LevelN true q41T 7 q41d7_22 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x14242485c908881c513b495d2b94224200f14484,0xc07167332da9cccb999984eee884ef4348,0x438b4cae48003e89335d111126731121038be4277,0x343480e3090007d20d12ba224207178480e30e9a2999,0x1a21cccdb32d4501c64a82fe85aa52d9973332a,0x1a0055f0f8732db6e667333208f4b7494a,0x2a54cb999953650513293067d222e499,0x1cccc5294a99994995475d00cc01997ad7ad33799,0xce666071a0e361c73a0e3bd01000e3ca52953379999566071f0e40a,0x2aa211038d00d944e939c173a038cd1cc8d117224473e5,0x1e7daafcd670e39cf9d701b3cf9d1422275d42427359f97956759e8,0x2da4071fbbe688df54436b9be68007d239f3888,0x186e13a4e5859e21210390f38a239c001fe707ce39f3,0xc44475d44072188e5859e39c7795cfbe4bcc8cc,0x7bc6778885864f7980e45dc391fb22161de574f7c998,0x6233233bc677880e49119991168b66466677,0x3181c9733bf7880e4de8f7a2a95a2a9991999910b0f8,0x39999981c8b03938728c8c0e521c9733321610b02828883,0x30871101c8c392476a20395072688ae0366222a4472c72c7c7d,0xfd8cccc5df60395fd8f8888587dfab10e581cb7b5cb11da056a10c28,0xd0541501cb839787300e6311daed7b97962239a730e641ccc39a273488,0x87350e6d5c39b8738ae1ce439d200cf58e478396c76b3ef70e65da80e77f7227b8733,0xac7bc8734ed4b84019eb1e588f072c848fa033d63da43f83f888,0x3111cb1f7ef6a0ce12171c073c802c301cea221039ec4073e,0xfc6666660722c0e7f9181d003a0e677ef99330b085867dc,0x1cfb999f7bf7c5df733ee67defdf33266161f7e82b8c,0xfdee1d0963f71c266519bfefeb1c019e1cc720c3a11f93dda,0x1f6664e4e07439f4fb203a267207450e8dc999f196b663,0xbcccfb81d1f2303a40749ccefdc3a57683a5f6ab56f8fbf7efd8cc,0xfdefdf177d80e99f415cfc5acd874358fdefdf03a6ac7efdfb5b3ef7,0x21d3963f7243a7f6815d0432a28dff7f019e1cbf979621f9f962b1883,0x21d38fc7eed783a5074d01a5ee7e880ea01d4792b56e4057bf1f7e0fefdf88,0x1fa1d09631f7ef683a5fd0e9cb10e9ff7ef6a3efdfbf43a92c7eae02c3f43a9fd33,0x1333086866667f7e999999999c72c72c7dfbda33,0x4cd0e39600b0f6befded199980fe302c21d503aa81613fa7f40b0fded7d,0x2666738bbebcc8fbf62203ab4464b8ad10b0]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_23 : List (List Nat) := maskRows q41W [2,4,3,0,1,13,12,5] [17279131,20799,17269967,17260687,17254175,17255199,72925,147677,12511,103775,26751,26687,2156763,22154079,9839,9823,9807,2175,2167,2143,2135,21119,61823,17535,17527,17519,4223,6527,8831,9343,2687,28287,9791,9775,2111,2103,21055,61759,17471,6975,4159,6207,6463,8767,9279]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_23 : LevelN true q41T 7 q41d7_23 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x3181ca2d68ccc880eaf1999999990b02882384,0x13880ead1cb0033e03ac457888880eb3111181d683ade62ecc,0x7efdfb10b0dfffd35cb8e3006ae64672075c8e4cc8c8,0x43acefffec41ae5c71cb0033f92b47244444442c28a68,0x34d0de651999df33bd14075df51ef50b6b50b7328c,0x1ccca303af5002af87c378db78fbe677823d2d,0x3a554bdea8dbccccbb7321d7fd2e10ec76cc,0x3067e4f2e38cccef99dea81d822a9991dacc8cc8,0x688019e033fc1d86a0718882ed501d768ed11f6806780cf4e7ce39a2075f8,0x18ae1d8bb55f97968a03b1d5952a4472871888e50ec9da0eca1d9bb59de03af7d,0x21d97d43019e91daf7a03b0a42241a222225742222,0x4888912103b3c076880ed315e2bc24072e80ec715e2ba22e,0x28906908888007c888888888a021aa2424072f8,0xd5915e2ba22242072180ed501dae2bc574444444444,0x1444444444444442222444422222222,0xa0721480e5901d862bc5744444444af5ebd7a2139a4076c,0x406ca2741db628801991d1c1f501db62203b7076f88883838,0x188eba880ecf01dc22a407718aac4407308a901dca2aa1dce03ba07754,0x51774706880332000fc407760eee5d817600b0821b451142275d54,0x21cc43acd4ae1de03bcd7e903bd420717e83bd877ca81df43bf54aa877f0f0155ea80f03d40782,0x3d00cc0045d41f5d077aeba0199d54eaa75550f07d5543c241c41c402c3,0x1eba8086f144511445101c5c078c072d8a901e162ab1d4751d0786,0x603c3f5503c454aaac43b40770888019e9daa210067f6a3c1da6a44104398,0x3422741e243c52730f161e32222228444448e61e351239878ee5,0xc2cf11cf9f344440eda81de83c7a0790e681e4503c972f2a222257,0x628f076ae83c98794a203ca8796058be0ed7d0716f25480e691cc3997683cbc079801b3e,0x281df43ccf2f2c075fe701e6a3c81dfb943998765a203cd879cf254424244,0x28881e753b495d2b91111111114043c3401e261e78eac3,0x6b9d7444480f3f01e822bc57444444344444444,0x1444422224444222222224343333333,0x1344444444af5ebd720f4261e88cc8d139c7683d187a4ed57,0x43d287a60f4e1ea03d4d701b24646610f4cccd110c3d51d430f5675e3a,0x18eaa07ac0f5b52aa1eb83d7d54cc3d8199980223ebaebaeaa7553aaa87b1,0x1eaaa1ec8ccccccccccc21f199999999980f13333,0x9999c751d4751d540f6752aa66610fccc8c8cc3cf187aa,0x4ccfb47da888e69cc3da07b50f6c81e910cc3db87b8ae1ee43dd572ed187bb,0x9991f68d39f38ed2207bc33ae1ef7b55cf94cceac3a87da,0x4ce23b41ef83dff68b9a1121a21207c044e903e0a07c2844,0x29cd3979a2272a574ed07c344e50f8895d2ba14144402c7,0x31070691115222222103e2a407230e491ce203e307c788,0x6b80d9e588ed4472c7683e473e74505cce82a3987c90f3fcfae83e573,0x10f971da8e7cf987344e6910b3f2d7e6b3d728823843888,0x5139639c72c5788888a911111dae50f985ce80f9b4732,0x9f30f9c1f3f9f3e6881d7e22bacfceb8158e60b239f3a280f41cfaeb987168,0x3ce3b5cd6759fb5cbca54150182fb48861ed8fb552a07b4ed4738e7da,0x1e5ed00e444afda0fa01f47b5daae03653b5da40fa41f4c3ea768822092212207ac,0x503eaa07d64e5844e69da4444ae803912ba574]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_24 : List (List Nat) := maskRows q41W [2,3,4,0,1,12,5,6,9] [7455,46865439,79483,75387,33407,33375,34991,4720695,61053,47741,68671,33399,33367,33391,33359,99447,20094,14205,43643,27771,91775,91743,4694079,28223,12669,69755,117883,92287,92255,118335,10655295,53951,53943,4287,4279,29887,18623,447,58991,26750,14489151,51775,15727,15471,16751]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_24 : LevelN true q41T 7 q41d7_24 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x4a8a08c3de07a4380fafcc3ec730fb301d5bb5da44ae1f683edd70592110830606f944,0x10f5a04083da87bee5e50f901f33b489da02c405883ee07dd4420fbc884681f7c3f02734,0x61113b495d2b972a2544444ed257e1f0e65cb,0xb6dccce666421ea6ea294a54cb9c99,0x1995374ba5ccb96dcccdb32d4207c04444,0x145aa52d9973332a6e5ccca43088ce43c5239,0x10fc290b0e29a78733332e666666667be67744,0x572e5c1f890fb2a5765cb9972111db6e5cccb99,0x39393281f8e6512552a9c78da07e46d03f2b53,0x2a7328889321f8643f1e6227481de80664a4ccca9b,0x2e1b6e1112187e4e58bde111121a36db,0x2db9732e667be6770f1681f0fc9ef2294a54cb,0x199c99953c6dab33333271e36dccb,0x33321e3103e222222294a54cb9999536a6db,0x1732e66610d111726666294a54cb9999,0x5254db4997332b0870e265ce66644078e,0x14840fcd0a529532e8a1cccce6664207e7480fd0a,0xa94a99999978f1a326a6a999999999,0x199999cccccccc5294a99996d03f4deedb,0xb99c0e721d6f03c8a07924444455eea6db6e65bc,0x10fd41faf1111103f62af7536db6db6db6db,0xb6db6db6dbc4c4cbe29488a6de3,0x178fbf7840f8a893398db7168b4602cdcc8cc,0xe778c0e8399dfbc407c7f47bd154ad154cc8cccccc,0x732303f6c2c3bcc82ce7dc3e47987ede1f0e65b73336,0x3996823d2dd25294a997393332a6e9a29,0x344cd13336ccb51407c9fe8fffa16a94b66689999,0x2aa0055f769121e52ace29a789efde7bccf7eedf73ab172e,0x2b83f719f654aecccd193333321fbeac563a39f83f7876a84,0x9fe7fccc4ccfb33d067e4f2e35294a9989,0xcccaa039f4f76fbcc87ccf514d14d133344ccf7cc,0x7bd1407cdf51ef50b54a5b3344cccaa80157c3e1ccb,0xb7333df33bc11e96e9294a54cb999953,0xb05a13dc3cb769c24cf14f14d19333de7bcccccf79,0x3dc3f876bbe6770fe266bbb4b971f654aecab0ec7699898,0x267e4f2e399ef99dd4a52a666626551daa187f0,0x14805a3cfc1dad103f92474033112508baea0d11123a4,0x14eba01992893d4510ba4e603f9a8fa448ea3a8eba,0x272ba4faeba99ebae8ce3aea3aea0cfaea0e3a,0x1eba8ea3a8ea3aea0fd1e5c1fd3a4f6077d80feb933e9,0x1801c9e0e87e0efd32184b2643fb4f7ee1e5fb52c3fbf6a666654ac,0x1bdaf6ccbe66770e7781d2733bf70f31da0fa3eed7bddaaa56ad54,0x1ccbe666560ff1daf00d28f76bc1d2bc1fde103fc5db6dc3,0x170fdf7efa10fc9e5c97bdeedb884bddbc,0x663e87d7990c2781fe6667303cd07fa0fb01fec3fe4b99999507fd0ffca,0x1cfb93dfe87d9]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_25 : List (List Nat) := maskRows q41W [1,2,0,4,3,5,92,9,10,6,154,146,12,118,133,87] [4511,10293303,15339575,18681919,18677823,17698847,9255,1127,17431,1559,1207,1303,10279,2151,18455,2583,2231,2327,6656623135,767820319,440664095,8719,591,21561535,21561407,4456859,239,16543,8463,351,335,24591,37814303,16463,37879919,4161567,1933855,1802287,1605679,2129983]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_25 : LevelN true q41T 7 q41d7_25 := levelStep_fast (nl := 2381) (nx := q41x6) (decHints q41P 965 [14218414739313511252,16148502746538212850,17900466162119082017,12731880347936353661,723423678479601161,1694544378003062816,2368994606501888280,4091940222040804126,4252436105891815556,2572464937564692992,13454692422940226482,10942597602950282,12836306408997094402,12817822907320284611,18316192529260621824,3593905674790887424,16410558367256403998,71498918083132939,72075659495805667,3954475078694068846,2170744776285454049,3106962450405334571,16150527469196272158,649275569253912960,949716410647634462,14646233884912529377,6775076361575906484,4472667338120715,135985407198751166,16194444945350058526,71562677409931959,7327886687908801504,3106963160120047195,5442613884826649374,3018289345806272735,2427442062667164446,795900314474549811,805591339770972571,14402386126849445129,13093860455185653376,2164927425342341600,17703984996379320198,10230044699681315696,10229373360743430224,12359205910185659248,39961098966158155,8637768506212845192,17356741347759143050,10230973872906156929,3870381434078738576,3833094011554924094,16090103887103920351,2187028812777019400,7936155486848884267,7531775820031812790,14402353888332291627,16365565995767871620,4296590122284081845,2572151329948148224,4264349449971687995,12954793081268396091,16107198834629918896,2162501924753902088,5802897105676847148,3685035258153055493,12256304082878498,63622905885375291,12875793430632149566,2689252953054949552,16187148666214068448,2198820805857517141,2199134435261960672,1153271493088379877,22523875889560757,3178981410829175564,16149486655580713672,3227896948283531441,5616798104924586472,16149491307780890804,16365520191989342385,5766065475719257603,15997880020068344544,12889352963184309987,135870921814224906,16158411758334239518,2314852281727630905,12732439794095620659,1009384668774138552,3192505974326690342,16198124807399938015,18365924737982414469,12917643754961256829,18280885553333284399,4268042709654229133,12947884116863035844,2572602887485172483,2932881475780688654,235462539]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_26 : List (List Nat) := maskRows q41W [3,2,4,0,1,28,5,62,6,17] [90399,9461791,337951,215327,385183,695,16575,25791,671,27807,16543,24735,25759,34975,10399,61563,45119,26749,815,11831,66679,67151,62059,45615,27245,58495,58487,40061,27951,8547454,184447,55419,21631,9388095,56383,20457598,183423,139387,49279,236607,25903,21310527,107831,8511,8503]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_26 : LevelN true q41T 7 q41d7_26 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x399466ffbfa60714101e7e3f66666080e01ab393899e,0x19f4e20810ce41022204b9184506f5eb0e288f96223d1e4,0x1689e4f237e7e6ddefc97bf236db08a4db,0x5b6db6db6db6dc7dfb5621a2225ef7,0xddb6dae6d736db4444bfdbfd4444d24,0xea22e5cb90cd33313392ba7266262266623,0x1e56db6e39c73ed24436dfbcda222377,0xdef744bddf31026db869caeee86da473bb8,0x613c2051d1082057d43480e2cf9b102cdb6dc3444,0xa27343e7cbceacbf3b8817bdef77cdb86df34444,0xdeedb47caeee1c44444436e040c08193443,0xc73bc561035117bc4455911ef558206f9f3a287cdd0e8,0x3cc40e73e7156473e7cfde103af9b3e66869cd22167e5bd6,0x6b5dc438886f94d10e39deb45e2222222ac,0xfbdca2079f3a040fd1cdbe7cf9b62080f9a22733388bd6,0xd6bf3e7451cf9c738ab3de59eac7cadb6dc738e7da4,0xd59cb56344446ef565c410def7bfbcdd58ddd12f7,0x2db71cf9c558d1111bbdef76114db7ca0391040d881e,0x1f7aac6ddda25eee9a687332f1d9b2fdb,0x908166a6b5cccd0dcccccb684849289d0022,0x510ce6733314a52a66665126672513a4,0x101e37bdef7999ccccbdfa02017bd7102ea529533799,0xcccaa732f7529243f1a74008912654a9994949,0xe4ca2748a53e61f91b70d395ddd0db4444,0x31ceee21112f7996db72f1e3682089b4,0x11026d4d5332d2266665ccb104732dcb9c9,0x7265126504124ca8412ccaaf3332820994a6dc8823,0xccb6a72e5ccccb692209112654a99949,0x149c9944bc882599bdd4a999bcccaaf7cf08189,0xc082785866444677ef111020666733322d688cc,0xe778c101b99dfbc47bde88103554ad154cc8cccccc,0x3995a16111180357323def44cc666082884cccc,0x1104f339911020a63304156777e1036eb6082a9efda1028e129,0x34514d13336ccb5147ffff45020716a94b66689999,0x19a3e7bcf6840eb984e83f83a210fffce2667d99e3,0xc7bde8335294a998999c999810572fbbcf081e,0x1ef356081569020b28a69a28999ef99de8a3def514081f5aa,0x2a5b3344ccccd1f333e1040e1244169dac71271e,0x3ef419ccf7cceea529533331333156082c902b20566ac,0x3ef7838b4ce629533203ce4416ce5181c5bae84172b03f7f543,0x1480e2c8488869d24ca2e2e913a401e293291d0805,0x53a43a0924417a921123a8e8cd0fa48338eba,0x1e91127a9eba2e8a3ae9123a8ea3a8ea3a]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_27 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,59,43,17,97,25,10,28,9] [135199,135197,96374815,127007,856119,623,223,1143,2399,207,1127,377199,2383,114767,589935,8303,2127,1591,2064699,655,1575,2065195,2831,115215,8751,2575,2842683,2836511,4685855,3538999,2148383,1175,6652319,6668703,229791,9486495,589983,8351,3351,9503799,9520183]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_27 : LevelN true q41T 7 q41d7_27 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x5041807c2424240198888203d2a2574ae20c49111210419572,0x84542442840e2e9d20829105d510419a574ae820d041a8836432423,0x301c5c0662080b4a895d2b95020dfa2107089d75d54eaa75551073d57,0x1107440b4ba2808aa54150541511d4751d4755c41dd4afe34,0x3e5c20f3a849c98f00e4f2083310557b5af7cccef99def7,0x3ef7af5c410d52b5ea9997cccccbde66999a5d34b,0xb7820f5bb599326a6b7899e1f1c3cccc2d,0x1d25294a9997332a6e6666668ebaa028dd0174e8,0x39998a5295333249d18347448cccc5294a99,0xd003e2666666b56ad5b333041f75d565294a9999ad7,0x37ad999820ffaeab294a54cd6acff7a5456bd1438,0x4a6666668ebaa042050174e8cccc5294a9999999,0xcccccccccccd01c67aa3a01f19998a52959998a,0x2a52b3332666666b56ad5b3330420f5d565294a9,0xccccccccccccccccce66608421087d742112b294a,0xab333333314a529ba3f1081596cfc8845508466f5b,0xd1cc807c173a038cd147fcbcffbf3ac210eb73b88477ce8a399732,0x8848a1d0eb56ebae5e559d67a3febf9d9999edffedffccc,0x1c5294a9fe680e33d51d00f8cccc5294a99999999,0x333339998a52959998dd9da974e4b9cc,0xbb36db766c8424b65fb5aeeed4d36c99c,0x6d66ff22fd6af5eb5dad6b5ad99966ec212bf5f6,0x17ae8ffb1d045ffcb7fffffffdfff9bd01c6488425d143,0x2f9ffce8fef5a8b97fffe5415ca82fd884a777777,0x35bfbccccccdef7be5f042666665fabd75294a9,0x33337bdef99997eaf5d4a52a66f7e31883d6f8,0xf0de3cfb818633377708f32e213332f778db,0x719636c426e6665db99999923232222c,0x1c3ccc5294a9d99d9999999999999332,0x12301f79998a52959998a529599993333337,0x37bdf304276665fabd75294a9999999999999,0x199999ccccae213efd0850ba94a566666666294a,0xab1883d6f1e0851c10a599bbb847997109d997bbc,0x2dbc658db10a7999976f9b00ccd916eef32,0x9c3e7cbcf96fcee213ef7bddf36dbe644450db,0x1bdc9be577ddddddddd9dddddddddddd,0xeeeee9991180fbcccc5294a99999999999,0x19cccc5294acccce1be326731b65ba4a,0x1bdd4ecde666636dbbe6eeeef63ddddd,0xeeeeeeeeeeeeeee91911136dc738e77,0x6f7beee9111111136db6ddef7be4cfd,0x7327bf795d996b77ef999dfbe085458fdce5e5dff7fe5,0xf2f3e7e7e6b1589f8fdca215397d1ee7cf92b56e499999,0x64cccf3330cccd4a52a66666666574cae,0x6666673330cccc07f1a94a566666666294a,0x154cccccd6f8adf199982157e3af85294a9999999,0x199999999999cccc02c6215bae842bd65294accccc,0xe66294a56f3fc0337fcf779f33e6b972ee667cc06973e5e4,0xf3ac215ab73e4e4e7cc30b72f3e7cf9f5d2cfcb3333322163ae842c851c,0x10a7a17502fde666294a54ccccccccccccccccc885a,0x21c73a0203d0101cccc5294acccc5294acccc01f14168858,0x6b885bc2a0c842c816101202172834410b405853acc333c2323c,0x399993927d661e66085d4e930eab8aeaaaacc2,0xa217bd93928868689d20022cc4cccc45257,0xa8a8a0b3266442f6085f3eba3cc4c5086010c2acc0c3b9e,0xfb300720102c4cc10c597e758421d6e77109f7bf3e75c080d7e6218c38e73,0x871fe7cbcf96f7e4e7cc29f85fce75f9d710c9cefcef7add75cbcab3acea,0x1556ac0572b29575294a5294a954d6acb56d6bd6be56c,0x110ca0573aadd2aea52a6557bdef9710cc219ef7ccbf57af7,0x2a52af7bd655d4a52af7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_28 : List (List Nat) := maskRows q41W [4,1,0,3,2,5,17,10,6,9,56,38,26,25] [8463,598063,8751,8335,6692911,9543727,835935,1999199,229727,2015583,590043,1654879,524925,524413,735,731,229599,622687,622685,3227871,3178783,3178651,6701087,9552959,9569343,1328191,525375,1311,1183,1179,264231,2319,4704303,2599,2191,3967023,2967599,6717495,348215,266391,135199,954647,4887,2871863,2249271]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_28 : LevelN true q41T 7 q41d7_28 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x443475d08699999990a3a15082ea85fdcccc5294a90201221a838e7421afa,0x8101cccc5294a999999999999cccc5294ac,0x3999997bdef939399997cccbdf2f7ae21b2f7,0x7a0201755eb2af5ab5f267332f821b7ae84372ab5656656,0x39999997cc10de21c2b65c16c56bd608b37ad7ad7bdef7ad7,0x35af5af58431871caf5c438f30e3f7bf3e5e7cbcef7adceb81000201cb5c43957,0x8163ad5abf2dc437deb5eb5f96b5659ef5ab5eeaba95821ceb656,0xf5d015cba94a52ab5655d4accbd6bd6ccccccc9c,0x672b56ad5955af5af998ac50120eab759821d28d210d1568074,0x221d7043b28bfd210d357210ee21e2835c821a80b0a741fcb980cca090435d74,0xf2b6d3def72fbdcaefcb7bddf2b7ca8890ef7,0xa3e56eef9588496db6e1fbefdf227bdee543,0x1bf2dc4365ef7bbe586df2a5eede7d9fa217843ce66087a,0xe4666664085fcc99ad5843d887ce7e8f7310f62129f80720854f086f,0x6e8dfb97d1ea288e510f3088d887d10fdcbcadf2fbdee5,0x3ee5e5f5f9796e04fb979431572f2a72a72f2f2887f441101cb412e34,0x1410c75d3a44e93987c24e688885cc84259111224273,0x3cbceacafceb8871af5ebd7222222e6116d0a10390a2272f3e5,0x3cebd7af5d3952ba20881444444444444444422,0x4424111207214e7cbcf96bd710c95ebd74444222222224,0x14444444af5ebd73f1fb98882a94178c439574cc24d,0xa697bd081f1510d0d13a40045999393ef7bc9e,0xfa67c9e9e44afc8db6c22e36db6dfbdef3,0xb6d03e2a22236dfbdef5ef7bfbdef7bde44,0x513def79f9b6fdef79b6d845d6db6db,0x7def79b6db6d0d1113def7af7bdfcbbde,0x15def7bde6dbf7bde4444f7bdea6c220ea96e229,0x78b77b0580ef11381c8bec4fdcef90221237fff4d3a3c,0xe4c8884c01abef4fbd3c822144437266447bd01c8c39240887ccc,0x1104f82223dedfffd86e3cb977bdef7bdee4ad5b9016f845e8,0x3fc7e1c8c444c72c72fbdef7bd571114222eaf1fff11cbcb1ef2e,0xf977bdef7aae2230446d5e01707f1f845f8fe3ff7bde8fe3f8,0x21c922044747bdef472c55fdef7a0447c55fdef7b32d96,0x722d16ccb65b3def7aa965f6ccccefdfbfb3de,0x7deccccc11219999e1123ef7bd541124224ea9ecf7bdecc,0x733def7a3f8ff3333323f8ffdef7a3f8ffde,0x7d01f1ea4541129ef0895f7bd1522af9999ef67bdeccc,0x73def7844b7aae225c44c55fdef797dacbea9915a2b2b151e,0x3e8cccc8cccccaa66665685856aa0899b5844d089bccc,0x1c1139dfbf7f7bdeaa56ad5404160b8ed9608c15ad5adef7bd54b2f,0x1b07edcad9e112def7bd54cad9e113bef7bd54aa56ad54aa7bde,0x3e805c9fc7e11863f8fe3f8ffdef7a3f8fe03e3c4089e88,0x6b472fbc2247def4568abfbdef7bde8ad157f7bde113be,0x1ad5ab56f7bde05cabd7d517d97d844955044bd5ea95a3232a95ab56,0x6a954ad54aa552a954ef54ef54ef54ac0432a95a2b089ff47ab7aa9597af,0x6d6b565e22823322a954ef54aa778f7a2b5501732f112754113157aa56,0x6b56aa56aa5532d6cefdfbf7ccccf7bdecccc9999,0x6662d16f7bde5595699999999999999f08a1,0x3ef7bca5295ef7bc055b26727333314224333bf79,0xccccc88a2ed08a3ed2951e888a3d1ef7b988a1f2ce2247de8,0xc7bdef4731147cea544a9d54f54a9ef4475d54a85d8154,0x20832a02e9a95222a54a888221faeabd411482252a54ae04022a40829eaa54,0x1eaa08a5a8229a3d1d4602eaccf7bc7ecf75eaa8895f7bde8,0x7af7b227de9c8114fd08a8f75d64cc88a9f780af78106e02ebc,0x73d89ef08aa112def7bc1f204536082ac115622b2c22b6a82267e3bfc089a]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_29 : List (List Nat) := maskRows q41W [2,1,0,3,4,5,15,53,84,10,20,6] [34619447,229697499191,28445638711,34189847,129609759,431,1343,863,61799,1327,847,225551,2319,41263,783,888959,815231,1215,735,225439,889071,815343,1199,491695,719,225423,2191,147631,41135,655,99383,98903,211039,501855,59487,505951,32863,3103,493599,303229,148543,148539,148063,187580447,413791]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_29 : LevelN true q41T 7 q41d7_29 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x36b08ae115fdfbf7efef08b011620bbc2315acd88a8f77ee22cbd5ab08b3f4b,0x3822bb0178089b115f2fe889c115222cfdcf9fbdf3e05e8118fc04353de6fde,0x3eac2277de0f9022d39797deabd5d210e23de882828888,0x62211120444888e8e710058c44f4457af1cb1564455822d2678,0x333c59b116b6e38b5adc5b74ecab2a999a7b6f8f9f8,0x34fc5801edad4ffffffad5296cda666445b7eab716e29f8,0x1f803359c5b8b0636c3d0337efc31bf2f3d116c6599db7c667c6003d,0xac7e33ee6666608b778c45c2c7ee7d0163867b9bb97c,0x202c72678f8e2df1f022df266666672666665e63,0x88b933d1175ba6a52959822ec45e294ace7cc45c7288b6e6019b9f38,0x5658e7cf9f5d1f33232e6422edf3710b3f2df9acf7999,0x19993333cc3ccc33335294a99999c999,0xccecceccccce666199988bd35294accccc,0x1ccc5294addddddddd9ddddddddddddd,0xeeee9991188becccc5294a99999c999999,0xcce666294a5666670df1933966dfddd2,0x557faa766f3332cdb6fee6eeeef63dddd,0x1dddddddddddddd2322226db8e71cef7,0x37beee9111111136db6ddef7bcba445fb,0x3dfef6d33c08c0f08c149fbdf899f91184a007a22d691187f22313fa7b6a78,0x88bf11878055bb6a7b6a40ab651ffa368a045b7fce8118b333333f88c1,0xfe2313d99e3f78d4a52a66642907e177bfcccca3febf,0xa94a54cd0231988c7f9b7d0baf33f22323f1193f803d116bf6ddb4cfc88ca,0x1508cbf91199fccd2175e9ed846388cbc02ad3333333333336cc,0x36119b408cefc467fffd0b54a5b982340468a94aca7e7e6999999,0x19b665a8f9fffffe6811a4b54a5b33f3f3333399f3f2a,0xab9f3a28116dcf79f3a3fa3fffffffa3988cee7408d3e623504687cf3f9,0x68a167e5f9ad5be6666667f1193f88ccccccffafe85294a,0x1999999999999999999cccca046775d08d5a14a,0x54acccccccc5294affafe899999dffb7ffb7cc,0x1cc5294a9fe680f93d51d08d6cccc5294a9999999,0x3333339998a52959998dd36a6d9393996,0x36fb6b5be7fb7dfbf88d7fbf7fffeadfabd6d36b5393396,0x1b7db7dffefeb57fd5b676b5b332df6d611b1ffdb7fd8e8,0xff46ff47f47ff3ffcfffffffff3ffcd01f268a046cd147cd1cff,0x79d1fd15a8f9ffffff11b547f456a3e7ff911b1ffcfcfcfcff5bff9,0x1c02ad93dfbe662a67bf799999911b6237046e88de52a23de,0x3ef2ee58888a223def7a3988dde7f88dff7e2381546d1f8049,0x447088e211c746fff9d003cc47275dae603784729515675d7bdd73ebaebde,0x14ebaf7baebae829085df0c7550ba117dd1761d08d6ebaeaa75d75d08e6,0x3d08e74e93a11d153aaad4afd557a99dff7f0c779da930e687e4,0x7ddaf0734eba11cc239e6666666667d99ee452b93314a,0x1566926a27bde433999999f667b914ae499,0xa4a274823a26727314a78de77ee23a704752c5b11d6b1,0x733ee66656ef823b3df4476ac447776b326733bf7cc11deb1c,0x1fbf73efdfa23c1fc88ebe623b13de11dac067b7cf30fefdffdec,0x19c9f7bef84762c7def7d3fa7f7ef5f407f2be88f1572fc7df3,0x3f5fd7ffd11afef7df7bdcab111dcfebf7bdf7efbe99a7d,0x289f6ff6b7d]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_30 : List (List Nat) := maskRows q41W [4,3,2,1,0,15,10,20,5,54] [33079,10655,10639,8642831,10367,10783,123295,73919,73791,255,671,339359,421279,422303,423327,83359,73887,73759,223,102459455,223295,123007,123423,223263,216191,388223,277631,389247,14463,39039,38975,180351,201855,73855,162943,162879,162847,599615,74303,79935,600639,601631,80415,79903,21049631]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_30 : LevelN true q41T 7 q41d7_30 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x733bf711e5823cf047a2c7332047ae6488f3c9eff7b88f6f7dc11eeb1,0x1c99fbde574f7fb823e3ee67dccccceff73b88f958fdcc,0x5ccb77fbdfbb6f333988f487cdb11b023d9047bb021bf7f,0x7e9e64ccfdc11ebef7df7debe9a847d7d5667df7b3de,0x3efbef08f658fdf779ed08fb911f8822e4466fba11fa23f39f311b7cf9d141f3,0x4e83a3988cee7ce3b51cf9f3eba11fdcd006973e623f22167e502c3cd67,0x40b088bb11a1cfcc06908fde7cc46ecc9fe7f863cc99999999999,0x33eccf00d233f76bcb8d4a52b300697423ffa1200a52b29f8,0x22407048128481f018f8f4481d3c51f8904ed5224173b4241b8120e7bc08c3a44838156,0x68fc479f7cfb0b005f21194e83a032086fb0e68242239c73e7cc45108dbed76970909,0x447f8900e7cfb41d3a3b40584485090b02c223bc47c890c121a2438487999998466333333,0x4cccccccccccccd0e39c738e71ce39c016133,0x101fc66666667da11d823dbb40584488091102c205844897680b082fb08d1bfefe190c37e3,0x7cfc1cd048473e6228c46e80d2335dda5cb8f9f3f00cf8f7256adc9daed08ed,0x88f71226245048a8916f08fb7f2f988fc4e7ce8a1f3743a3988d2e7ce2ac8,0x79f3e7ef08fb7cd9f33434e6910b3f2deb56bf40349fc88fc,0x28f99fff9ccccccfb33c60463def08fc335294a9,0x333393339823f3a122fd0918529b6d846a6db6db,0x5b6db6db6d0d111239c73bdef76b9b,0x2b9b6db6da22222225ef7bf31233f891af6f3d,0x448d891c59e8da0d37f343434a3db46d1b41a0049323,0x951bf9a151d091d0f3e686824782359501e7cd0d03cff3f7848ff3,0x43e7f3e60e6b9846ca282e654151cc46c876ae7156473e7cc484273488,0x159f96b816302c75c846d0920e6686887cc490f8d0d0a8343a3a,0x14e6623f8c846988fe4e7cf9fbc23fb99f3e6192394b99732118bcc46a73,0x1ab39f3e7cc47ea734e5e6b3f2d702c6058eba222222221a2e4,0x51172222222211111046d4444222222224,0x5112ace7cbcebd7af5d11111112bd7af5fefbfa0e8d,0x4e80231d76baebdeeb9f5d75e5dd75d7bdd75d74b1a87d08bd,0x1e8c463742357a58f5d75d08ffe848075d0917e848c2c7a58d4aaf555eb980d23,0x3421f4666689e9f499f4667efbefa7d00fe57555,0xa8fa312446667e99f19fbefdf746aeaaa248fae94a3,0x3d19999f5d1999f4667d7467d1f462490492f46249ba,0x15dd75d2e333e963d2c7aaa8927eaaa24a0c17ef460e6c2371855730bfc6b1,0x9d4312527550e7dd082beaa74b1eaabd557aa8b158d4aa892a125755a8b1a8b1,0x7ebb3a733ec77fb1e]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_31 : List (List Nat) := maskRows q41W [0,2,4,1,3,23,5,10,6,24] [603263,604285,605311,340095,32887,606239,75895,337983,295005,138399,49263,687,8255,59695,10543,34991,37055,103487,10431,8550503,8552559,8552551,10415,38975,180415,139547,139419,235803,235675,273695,423967,353615967,505266271,120176671,144415,49439,49311,53023,15135,126751,8735,426015,216735,278175,15007]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_31 : LevelN true q41T 7 q41d7_31 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x34b79f5f7fbf6385ff78fabfeb6b37dfbf774fed6fb7,0x18f88f88f8fbf63ec42cdf6161f5fd7c65beffdfec7b8,0x2fee7dfbdfe892c57dffbe2efbdfee66667dceff73be7d,0x30b06db78db6db6db6db6db79e,0xe67b333333331ae6d736db6dbcccc,0xa222666637ddae7df1bccccfbdfee7788c,0x3f6160fe3ebfb1f5be5fbf7ea21fdadf6f1f1f7ec7d8,0x31cbf7deccccccad5ab56cccc125b5aa56ad5ab56ccc,0x733333333333333333300b1892ead50497d6ad5ab56c,0x7333333009056ad5397977fdfe8a3cfcf979620d72e,0x4e23dcbcfdc9cb5849756e5e4e4a95397944980931b5b33bf7ccc,0x553333dfb8932f4ccc8933f2951e1143fffef72c7bde8,0x3ef78499c4447bc952a74553b02a9503aca254ebaaf5049a57,0x1a953de88ebaa952a548888a9d7552a0935c83cf7bde,0x9ccf976447599ef475ef7533e126dd4e4a4e015e,0x3ef662660937ebac9991271ef667bc1f3049affffbdcbe4,0x51bad5b97979fb9797c0437def7849c893a7cb0df2c72f8086b,0xfff5fbdf5be5fbefa887f6b7dbc7c7befbd11efbe,0x1f437cdf2f2c7bd339999f7e3ee667d58e666093b,0x158e3ef3980c03e049c2c733bf7cccccc1278b1e56df3f9f9,0x1f791395be5ad5849df3e624f3de060411bc3e6093de5e5f780b201644834,0x4a20a221139639c01638af11ef44444404718e58,0x188ab39449ea19a21c72d1ff5fcf6fb33333dbffdbffe,0x7def294a54fa680f9bd51d093ef7bde5294a999999,0x3333333ef7bca5295ef7bd46ff47fd8e8fe8ffe7f,0x1f9ffdef7be7ff9fe80f9b45024fe8a3e68e7ef7bd456a3e7de,0x1f7bdef515a8f9f7bdef9f9f9f9f7bdeddddddddd,0x33bbbbbbbbbbbbbbbba664462503def794a,0x54a999999999999f7bde5294af7bdedddd,0xef63dddddddddddddddddd2322226db,0xfbdef5ef7beeefbdef11117bdef36dfbde,0x1f4cea697a513a4128268689d2014699999999,0x1f794af7bdee452b91b6d84726db6dbf7bde,0x16db6db434444f7bdebdef7f2ef7977bde,0xfbcdb7ef7bc8889ef7bd4d8264f71284ab70192cf69,0x2161fbf84a1f163d3fcff061411cc3267bde5c1d7c4a27bde8e7ce3de,0x3ef7bd57128a251aafcf9f84997bd57ab8947f199999999847433,0x4cfdef78ccccccccd3def7bdef1999c738,0x79fbdef4738abfbdef55c4a40949abfbdef6ffbfcc864ef075f,0x4cfa1295d00fe499999105b333ef7bdc8a5727a43aff5d094b,0x44a64c882d999957bca52bdbfefe0c2c23a864ff3e7cdfbde,0x15de5cbbdef7bdef7256adc81d7c4a273e7e1267ef7bd57ab894df094e,0x68d0093f894ff095052cb4506254406f0158ab3a12a5cfb54100f302b1d75d0146eba,0x101fc9d75eebaf7bae7d75d745d76024fbae884a075d75d209414,0x7a12962533aa9d557aae084ba0619d74148c2f18652a9d75d082eebaeaa7555aad4,0x91111047644444444f7bde222244444344,0x513def7abd7af5fcbbde5def7bde4444f7bde44,0x513def7b44a9fb68d43fc4aa784aad5e8da37d47a8d43,0x1a0848f1a218158eb987a0]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_32 : List (List Nat) := maskRows q41W [4,1,2,0,3,6] [1684820703,2025055,26751,11711,5759,5743,26799,7483,429279,2719391,2717887,535807,443167,14272831,549695,38079,21375,26879,10437151,10440351,545087,9663,9655,3647,3639,26943,433823,6498623,540351,5311,752223,749215,9266079,747711,747839,533439,5858239,432735,539263,38143,15615,15679,6550047,6551743,540415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_32 : LevelN true q41T 7 q41d7_32 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x448ed0468861e804ab730f961e839fbc5ce8127f47322e7cf9a209448,0x18ae058c0b1d7e7ce8a03b5f38e71562cf566839ddddddddd343,0xa21a1a21a0022848949ddf20957f72257e4d2dd,0x1ddd2342300445fcc96ef884ac7b90abf26ee839ed2,0xee868edafbba646442564eb9c16839fddddddddd,0xe9895a33333f1fa046fc094f89fe44ad9095c212ba82561376ad,0x225784afd5bc825804b0f26eeeeeeee83a0ddddddddddddd,0x1dd3322312c46666666704421d6046fc094f812c715689642,0x22594aad2ae556896612cf56eefb777def7bdef7bdef7bde,0x1f7bdedddddddddcddddddddddd33223,0x89683333ccccccccab4ab96eeeeeeee83a2ddd,0x7777777777774cc88c4b499999999c110876,0x1811c1025420097455a25a884b5955a55caad12d825b6ad12dc425bcbb722dd3,0x9097012e225cab8973af5c88803a111a12111095a12c445504b41157,0x44b49157020040e8c8888c347957282333fcc4acf8cfde3,0x3f99983a40ab6661a40348999f46625d0e23744ba89713312ec25dc4bc0979,0x7fd12f5be12b7e12d557a34349897b312f956e897d12b1b469897112fd1f895cf096b,0x1027c1a537a3ddd2d4e8f74cfae8fa33333e90ba,0x7a3334343e8fa3e8fa3e8fa344ffa83fff3d,0x4f68dddddddd44343434434edd3a8949d,0x77c825ffdc895f937768dddddddd323243222,0x990980130275ce2524baddf151ee42a3934f68ddd,0xeeeee9d433f1f8faebdffa7d344d4130551284d,0x1de4a2a721175dba174449d1744488442600aa1542,0x6b957e888b74caa75d571307d745d1174467ef18981,0x3e33f78cfde3e8ccccfaebadd1309d19d56a7555d,0x3451a7d750260bc5db92216a69221a221a0985d4,0x7534d00114220877d9d944fd04c32574ae9e4130fee44,0x35f908c8c8cc8fb7244223232323444334,0x50c4c299999999c220877fc470c7f026222bfe826252ba57,0x14feaffd7d3edfb7d33223edccfb73333edcfb732d4,0x21490c0116ecce99f84c5098bf72098c131a26384c78990e4e422333333,0x10a4814a6040140878fc4c88992feae264c4ca55ccfb73333333333333,0x27db99f6e66667db9999999852938100421e23f132a265bfab8997,0x226604ccd5c4cd19fe66666667f88e28fe04cdc55ffabff57333,0x3f99e9e99fe62670cf7dbefe36767f4131686757,0x7fe4abffc845bd81eeee99899d133c664466826150c2920529,0x262670ea1899f3ae601d0fb033ec0fb03882413226882683fd3,0x44d0989a213167fe89a382130c26480af199847733d3d3358987aa333,0x1ed199f93dda888949134826940697baf1989a6134fc826a04d4f210479,0xa11221221a1a09aa84844e688826ad2bf6904d6257,0x14ae866611e8cc8c8cc0799f5ef189ad888e69cc3db207a4,0x1433135c26beb89b013635cbb4626c8cc8fb469cf9c769103de19d7,0x89b3ed573e5333ab0faed1c409b4ed2780691f84d278c4da9f6aa09b6,0x81614a881eb0d104db9fbaf189b80f48626e6104d2f84d587ada0c4dd209bb4,0x134a9d1221a1a2eeba2e890910ba4e913a44,0xd44a895d2ba7426f04de89ab02045d6a692222748051974ae9,0xa2544e44afc9bfffbeebaf7aa4ccd4f7bc89e44,0xf254137dc952a0697a88826b2a75d54a88826fea1847d33d3d344,0x4c4e0199f8fd11131289e4f22209c11385c8270c4e272209c5,0x44d52121200cc44413809512ba57138c48868271eb9047f248,0xa76bb426f44e457a82726007200e4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_33 : List (List Nat) := maskRows q41W [1,0,3,2,4,7,6] [5503,5487,5455,5359,5327,18271,12895,2935,2903,48319,7487,29759,22335,4735,1407,53951,5439,5423,76351,5311,5295,25663,18239,12863,37055,2871,4415,4671,1343,14143,76511,54111,31447,63692127,6181471,1072479,8420703,10207,30891359,37215,76767]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_33 : LevelN true q41T 7 q41d7_33 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x27f9e89caab896febaec0cc93a333333debaffaeba33,0x3fd4ebfebaaa89cbebaab89cc12dfd75d875d09cd3eba30f421ec3a3138d53a,0x1a9d557aaaf5d747dbffd76e746ffd7fd8fb7edff333ffffff,0x1abff57ffffff30f45d1f403e0fa3fcfa3ea8ea8ebfea8fe8,0x7aa3afc4e709cffeae27404e8d5ffabff57e8fb722d2eb4cfaa9d54,0xf5d5544e975d55a274c8c8cfa3333223332323e8fa,0x9f47d75d6eeeeeeeeeef63dddddddddddd,0x3bbbba6644603eccc4ea1999989d5333822ea3a8,0x7a8ea3aa842758aad2ae55689d7a9568970a952a6ffbfac5621e8ea54,0x7aeaa7aa27baa8051baebd3e9a82760fc7eebae413b353937a,0x7fedffeb77ae9775333d2e5dd00d2eaa72755513b5d75c9c825c7a,0x3d741a66a75d07a4eaa75d7555a9d7427284e5f5d016513a5d75d75d75d0165,0x7aa9d54eaabc825cbae84cef5d016502cbd75d07a50f63d74271ea7553aaaf555,0x7aeba02ca25cfae84c1816502ca0c3bae81d3848202ca15740b285ffa81a6c0b2d4aa89db02cb55e80800100,0x40b287a7e80b2f40406a7553aaa8100eaabd01360fe7d082feaa7553aaaf555eaa09dc,0x89dda955026c0596ab504ef54aad43a87ef19d4a952a11919d433,0x4ea1a209df3e8cc4f009e133ae040220fae8c4ea7bc67eeba,0xfbaf275d7bdd75d74661a72a1745d875d75d75d274278ba,0x2278d3a4e8ceab52bf555e8ea11991d4344a87d1d43,0x35cea199fbc67ef54a8750ce23aeba028dd749d75e,0x7c67d54ebaeba2ebb013c9d74427953aebaeba44e84f309e733,0xf555eabf5d19869da9d75d7555a8273884dd09dcae1eb0d13aebc7e,0x4fae8fa13d0273c4eb09d8f09dd027c1eb4ba2201f69d174442600aa1542,0x255c4f491570201d1116e9954ebaae27abae8ba22e8ba2,0x1e84f5909ec222fccc4f689eeeba0429d75d8185250a55d8185e70bd9d854ec036fd4,0x355ec04f7d5493a00e9d805240a528686753b013e152bf6027c6bd1409eb01f627b3a,0x3ff5d7403e03d087b00f45d54eaa755513e5d5544f989f400a9d75d8007413ea27dbb00bce17b3b0,0x6a76027dea557b013f1550ee81e07a106220dfaa9d54eaabd557aa827e44fd54aa89fb13f955,0x1a827f6a5548ba01f003e10bae8ccfaa9d54ebaaa89feebaae0400ba,0xf445f99f5d75d19f5d00f82213d6427b3a2dd3213fe2800500d7,0x114055eb91174801d088d090c8885018a0422a82814ab9572,0x7a207504464446441a80aa1572af0427ac07c09ec2d2ebad,0x4ccfaa8281ba140f53aaa8a081412282ba14175c50610054e885068074232232,0x12141c283caa0a102ae55c3ba8782221071d54eaa755faaaf55085089572,0x6b957142552bf5d175d80a13eba214289d75d7427984f3f553aeaaa2857a,0xf55c08075d7bdd76baa9d75d75d7414ac2f686a1a9d75d7555a952a54,0x227fc5032c6a540f47d54eaa54a952a54a814b02f71760552a54ebaa8953a,0xd4142d510d3aeab8a17a95fae8baec050c75d10a194eba1435d75d0022,0x3d09e213c7d54ebaaa8a1bebaae0403aeba1400281faeba0f49d75d54ebaeba,0x214b42f786a2a9d75d7555a952a7bd52a54ed7553aa952a54a85d8154,0x852e0be153aa8952a75d1a209dfebaae2872a57a82877a13d427b44f97428045040a02,0x11415d0100ebae808087a50f621e9faa9d54aa810002000854188f5d03a9090a1498298055e0bd017c830054,0x10d481b82a55450f0a1faa87760f07d08321073d54eaa7555eaabd5414402886a55409b0a22aad4,0x2288ea556a54f7baa9d1d4ed54a952a54a85d81540a4e17a435354a9d54,0xf552a54a9500812257a82890512d4a95c080254a88289aa09f92f783d620a27,0x140fc02882b904882424420efa828a113a4a8888804092ba574,0x3d09df3e8bb0ec083ac8a29e850d7428a85158a2ca95112b8a2d145d5c4fd0a11f783d680e4,0x8a16143a28845178314091214a02f506a70e0a1df841988a6126b5112a0a3014629503eb2210a32442,0x228cd3a4a8889512ba57a85ef544a95caa12544444,0x1a99849a9a5ef1a1a21a1a21a0022ccc9c9,0x1f7bdef7bdee44afc9a67a668277cc0111e4ce7bde,0x7def720a34146bc99867ef199989dff7b33de3333cc,0x73330cccfdef78cccfdef1999989e1f78fde,0x7c66679999ef7bd9999ef7bd57146c28deafef7bde,0x9f8f7aa3f33e851c21a275d1e0a3934e8c51d0a3b3f75da,0x29d7425d44c20316091dbfefe1ab0383f6bb461ed8fc9eed07b6eba13c4278fb5da8,0x1949114e24dbaebc67ee4147828f79051c0a3a147c28fc5200a41f180d2e93ad24,0x3a89ef790cd266113c69ee4ae9c84123d1113a,0x144147695caa126a69221a22793c9e34004509e,0x19f4a2254f254f72257e4]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_34 : List (List Nat) := maskRows q41W [0,2,3,4,1,6,9,35] [153663,59583,59519,63031,108343,153919,36671,56127,13373,8891,28095,28063,27935,21439,21311,21407,21279,19135,19007,255,251,44927,40063,41855,35199,85631,51583,51519,25727,85887,20863,7791,7727,8319,8303,8255,8239,28283,40247,59959,86079,86047,154143,2372383,154399]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_34 : LevelN true q41T 7 q41d7_34 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x4ccea69e9999d4f1a78ea00223333a8753d3e9,0x31067ea9d7b92a0a42148752a727254a9e4a868950ea1d44,0xf5ea952a1e41ffd1e76fbb99999dbffdbffef7bd57,0x7fabffef78c4d9747d09e4f7bde3e8faccccf7bdecc,0x1ccf7bdeab8a44148b57f7bdedddddddddcdddddd,0x3bbbbbbbbbba664462797def7bde3333ccc,0xe7bdef66667bdef55a55cbdef7b33534bde4,0x29d21a1a2748051b332727def7aba7bdef72257,0xf26ffbfe606aef07bc33e852374999332291f13def7bde,0xf20a481493c9ef07bceba13cc279fdeccf67bd57ab8a4af097beb337fd,0x3f86aff7bc26d7af7bde5d2ba7d803493a4f7bdee4eaabc955,0x7c25f3fa9fe666660537fc2fc7fef7bd57feafffbde136c1f46a09c8,0x6a0a25f7bdeabd4149757ccccf7bdeccccf7bdeab813b149957,0x1f7bdecc42f79111333c9e4149bef7bc95d3a4,0x505271049124424444149c8051a113953b48888293d2ba57,0xa11919199184922442232323234443344,0x260088ccccccce113963963b51cb15fb48293d2ba574,0x6b8a50ed5714a2462939137affb7ffadd445d32b8fde3f54,0xf5ee4aaf5c85d109a1eba44136e89d54eaa755faaaf42948bde,0x28829390c824992210a5344e92a22220a544ae95d0852a8a56,0x1e8852ba2e4eba5dd002244136e7d54eaa7555eab90317e881d784942,0xa21106b02a855cab87f544eaa7553aafd557aa8829512ba57,0xa5714b152b927a60529e20a59dff7f2c063199066b9172e,0xa264fbd33993c8296a39132051462666460a59c14b7e,0x2293c52a7bde14b82977def7971049542f79111052ca7bc95ffc,0x452f7e134452f813e14c1a298605307fa298a802bc298c53227b7053286b22fc5330a67a3fd,0x2299853440593f06b4e806ad4134a29a4c53540a69eba14d679eebadff7f0d6b53a,0x1ebae84dc75d545d3d4aee974f5d7913de4a9ee4eaabc955,0xd4314d829b73c28e84ec0a6e027dd0a6fe853874629bc538c2c6406ae0743c814c229885338a68,0x8a6aeba14e20357006ae60a5cc50a7214e6acc0d6d8b1c0fae28a733052e660a74,0x704bf75d09a39999990a7015882fc8601cc0d6f998a5295203fa44dc87d8,0x7a1393d0a1acccc5294a99999999999999cccc,0x15294acc56664c66031a0933e4115224e228a2332605358a70,0x3198297452d816614ea29d80b306b80e11ef08a914ee1f6451560a5d14f1829e453d6ffbfc6031b,0x399181268d72e38cf4cfa73279053dc724640a2b8c8,0x733332323222222222288a3288c8a2288,0x185d0ba33204426080e8c814f90059a03ab09bc813d028b3051cc640a7d8,0x2059b052d80d5c02cc29f853f8166c150180598540f8526e0a78f7bc42a0bdef7bd9e,0x14afeccf7910bf2ff333330910bdef78bf2,0x7ff7bd407de44a828cbdef7a8a9457ccccf7bdecccc,0x7def785417aba574f7bdedddddddddcdddddd,0x7777777774cd10c519fbdef1999e6667bde,0x3eccccf7bdeab52ba7bdef17e5fe66ffbffbde,0xf84dda275ef7bd5faaaf4ba5749a21fbdef727555e4c,0x733330bf2fc910bdef78bf2ffcbbde5deccc,0x73def7b33304dd9a274008bdef7abf555ebdef7aba57,0xa7bdef1191e6666612217bdef1191fbde,0x99a218022f7bde3333ccccf7bdeccccf7bde,0x35d2ba7bdef73e7bcf7fdff980660d85ee7cc3fbf3f7bdee7e,0xfbc7ccd0d39a00d27cdfbcb3acfef7bdcfdee4ad5b9167,0x1f4ccccc99999999fbdef294a54ccccae9,0xcae999999999333301fc7ef7bca5295ef7bca,0xa94af7bde]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_35 : List (List Nat) := maskRows q41W [0,1,2,4,3,5,9,10,73] [161439,257321019,26779,56682555,17711,77359,5981343,16204831,46450975,383,367,51999,56095,415,180635703,181061663,99306015,217631,119455,13649983,51807,12798063,13650031,218143,218751,126587,74627127,74562623,66468927,219263,172639,80095,219775,69505591,69450815,83679,58375231,34520125,34561135,41695,309879,220279,85599,15583,85535]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_35 : LevelN true q41T 7 q41d7_35 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x3bfffbef1a21c37cbef7bdc95a3922222397de,0xfbd7b5af54cad7bd6ef99deb7bd57ccccad99954c,0x1ccad5ab552e0c8ffbfe127affdffbdef7f7bdebff7fc54187d1,0x6bd71509ca1fe2f7e5f7bdeabd6ad57f7bdef7bd57ad5abfbde,0x1f56bd6bfbdef5d7dad6ad7150b5b30543552a97aa5eb7bd57,0x37aa03245e2932af5ab552f54aa36db78de677ee2a1d2f7c,0xe379997c798db6d8a88cc1513dfbf7efef7bd54,0x1bdea8db6c24fb6dfbdef36db6df8526fbde,0xfaa997cf3f7bde6dbf7bdef00d23f541515e4344,0x262a0eba227691113de442e52222228e71cd12ac,0xf2d588895eacae2a12bd7af5d12ac44af5eb9790529f2a20a8bc,0x3de7be43eff4527fbee77ee2a30546e36db6c25037dfb8a8b,0x297bb629652f76db6db6e1b7ef3f7dfbe,0xc21f93cb92f7bddbfbf611112f76db282,0xc14032528445c889028a1121139603a1476a054745744,0x111d502a3e05438a8bd7adb6e1b843f27bc8dfbde,0x61f8067c7b92f7e4844446dc08eb8bdd1b6db,0x5d9da974e4b9cc766db6ecd90a906cbf,0x16b5dde612217bd93928868689d20146cc4,0x399988a4aea7cac54836db6fde7efbf7c89e,0x7dee543bdef76dbe56fefde54444bddb999,0x66648c8c910b33314a52a574cae999999,0xccccccc99a218022cccc5294acccc5294ac,0x1cccde6c03337bada27bdee686fde7ee5e7ee4,0x37bf236df3e68888df3e5bdd1bef2fbc60a5b8,0x15836dfde5fb1ef3f7bdef7dbfdbbf87ef7d149e9e,0xbf7bde4f7df4bf815182973bb1523eceec5468a5d4444443,0x28b91117222222221111104a14444222222,0x91222242c62ac8af15d11111112bac6bac68e299,0x36cfbf6cfbfdfa297b86f8fa2a4bec7d6dfddd2fb7fb7,0x5fc3622b7e8a5f2fadb6feddd8549ba1b7664db,0xad5b16b58530137404d51524ae2df4530b3d74816015292e9e29,0x382a57a14c4e82c73c4522a521fdee298fd6ec56b534d8ff2,0x97c0a95f88b58acb57af5a086ed6b762b58531ffef15adf162,0x36b2fb3ff7e7c8fd4c712f3efd76eefe8a65b315276,0xc59b762b5dfc3629989b8748a67741686c47fb9,0xfc714f160b359c5be053433dfb82a5b33ee7d58e666660a97,0xac454c60a99f8e7ca1d3454bc70df193398db2dd255eea,0x2ecdb799998db6ef94dad4e4ce5adf16,0x3fffffeb57af5b676b5ad6cccb7c5ac2a6bf5f63a283,0x393387d747982a47142a6c54e2b30363e7bd99ef60a91cc,0x454ee0a97e70c54d07d7e51277e47ef399999933333333,0xe666294a54ae995d33333333333327e33,0x27ecccc5294acccc5294acccc]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_36 : List (List Nat) := maskRows q41W [0,1,2,3,4,10,9,5] [7743,110543,155343,73311,55515,27910301,33663,44736727,23437527,8319,8255,38871,40391,69079,3711,9823,69759,155535,40239,110735,59951,155679,96831,68927,155967,110911,74559,74811,156223,156479,156735,21055,3062815,3026975,67735071,156975,111151,157247,63551,8163359,8174879,41969183,8157215,8251167]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_36 : LevelN true q41T 7 q41d7_36 := levelStep_fast (nl := 2381) (nx := q41x6) (hExpand q41h7 11 12 2048 4096 [0x79f3de7bfeffcc03306cae5e7cf98a9e0fb1cf987fde7cf9f3e5e7ef273,0x144f79bf73f3e6dfb92b56e4eba59f96d4d36c99c,0xdadf6df7ffbfad5ff56bb5ad6cccb7db5854ffff6dc3,0x5f193398dbfbba4abfd53b3799998db,0x16fee7df8fa799333f70550667dcfbd7d350aa1faacc,0x3f7333decfb9823d963f73efc7df8c99cccfb9f7afab1,0x555beab33ee666667dcc1544b1fb99982a8c54b608f3ccc,0xe640aa0cc1548b18153efc23d847b885415457e62a933b8a8d14ee2a9455377154e2aa053c73,0xc0aa47ef30fb221e449e6ffbfc4447913de86e3def3,0x17ee4ad1c9101d5a2222043d88f4885877eedb62a6730552f7,0xf7f7bdeaa5ef546c5548aa7efdfbf7bdd84a31503e7e6dbf8,0x1cc154ddfbf7f7bdeaa5ef546db7d89b6fdef79b,0x16db6fc2a0bdef7aa997cf3f7bde6dbf7bde,0x382a9f055477eedbcec4f3bf76f3d976f3d977e3,0xf807f7854f41a2181021555e444444422228e7ce2ac44,0x14af5ebd7401c9e44f79108252112272a08b4127b56222574,0x35eb9f8066fb9c0aab603900720aacf0aadbd34d2db6db6db,0x16db6db6db6ddb32d999998b7316b,0xb6db6db6db6ed96cb6596ad225adb,0x2d80666db6dbf7bde6db40fbc8888db7e,0x1f7bd7bdefef7bdef791113def79f9b6fde,0x7dee38e2cddad6b5b7776d6b5b1bcb5ad6d,0x7377773332cecf45576eeeddddeeeedad6,0x1b6eeeeeeee8aaedddddddddddddddd434,0x14446dbf7bdebdef7dddf7bde4444f7bde,0x16dbf7bde99999923232442f7bde5294a,0xcae995d333333333333266886008bdef794a,0x152bdef794a52bdef79f3d7af5f300cdef73444,0x51bf7af7e68688888db7ef7bdc97bf27bde,0x3e77d7af5c006671ef421a222236dfbde,0xfb92f7e4844446fdebdfdef3ddd8dddddd,0x63b1ee991137ce0c8d09109b6fdce3dc97,0x6fc9bbbbb1bd8f774c909109b6fc2abe3dc97,0x1bf26eeec696ebda36fa64644d89198dd23,0x12be83b2dddddd321234255239c73dd222f179b7e,0x2fdbbc97bf26eeee83b3dddddddddddddddd,0x2464444db70247204aadef7beee911111113,0x16db6ddef7beeec6eeeeec763dd34443,0x28688888db7ea23dc97bf26eeeeeec763dd,0x776377535ee9a1a22236df855847b92f7e4,0x134444dd434bed1a9af777774d28a2288,0xd1ba89e4f237e7e7bbc97bf2184aa3333d3d,0x1330f3d109e4f1ac4ccfb4667e3f7685450aaa01a5e01fde33,0x22ac45597256adc85048688482acd10d0d055a221a4734,0x28890909090844412ac910910d3de34844,0xf344444434ae95d110855aa211a1a7348444,0x510d2ba572e54434ed1a26eeeef63ddddddd,0x3bbbbbbbbbbbba868888db71ce39def7,0x1beeea222222236db6ddef7b9763222d,0x511111110888888890559a22222227fce3f,0x62b47ca2222222222222222227f5bff9d22,0xef8cfde44f79bf2272568e428848844444,0x50825692116969079d4883f1f912ac444f5589e4,0x51113cfcd12bd7e4ad5b910c55a21a21190ab6222,0x4910d0f94eac33ae2adccebd728444343f7aac42,0x182222388344344433ae2ae0cebd73422223,0x3070688875ceba121fbdef1422212079d444,0x144ab12ac2095c44444489111ccf9a222222257,0x1af5ebd7ae9daf792ac4ab110b9488888910f9c738,0x6111111112bd7af5ebd7]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7_37 : List (List Nat) := maskRows q41W [1,10,0,3,2,4] [21663,39455,27903,18799,27967,28031,21743,28095,39551,39615,21823,28127,39647,39743,39807]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l7_37 : LevelN true q41T 7 q41d7_37 := levelStep_fast (nl := 2381) (nx := q41x6) (decHints q41P 530 [16674145952249378326,6614492934658979432,8482355921295881419,7758258936045008502,16220940955570783772,12978813265476718802,16167466232294656844,12882389990007496885,6291783613534461116,8597406129131806508,1967495686397877004,13032088543251410919,8629166108763802444,13666982151644409871,1043726650602222317,8202305553392422388,5221939658875422535,886559048479846472,20134568167544689,4676720265865061676,4490867781179520223,16653842923951878887,2185025215305330165,12818685401792007604,16745560310246429165,15582706561234335808,4504739055095084882,1218303433044404703,12746627860117182155,13668641985443235724,14750107691575566541,5122588477846173618,6157770664456677149,12737737019746519112,3347431364058614861,889607505139238021,2922260512528975067,15197024731153902047,6606209037797514881,16509188924172555752,1289470427070275204,137492683944550190,9504018058582287646,7046833678630118686,5830133284063633761,873232135828769973,15303620079448284123,16537221029177939041,9576093735164162241]) q41cfg q41l6 q41n6 rfl (by decide +kernel)
def q41d7 := (((((q41d7_0 ++ q41d7_1) ++ (q41d7_2 ++ q41d7_3)) ++ ((q41d7_4 ++ q41d7_5) ++ (q41d7_6 ++ (q41d7_7 ++ q41d7_8)))) ++ (((q41d7_9 ++ q41d7_10) ++ (q41d7_11 ++ (q41d7_12 ++ q41d7_13))) ++ ((q41d7_14 ++ q41d7_15) ++ (q41d7_16 ++ (q41d7_17 ++ q41d7_18))))) ++ ((((q41d7_19 ++ q41d7_20) ++ (q41d7_21 ++ q41d7_22)) ++ ((q41d7_23 ++ q41d7_24) ++ (q41d7_25 ++ (q41d7_26 ++ q41d7_27)))) ++ (((q41d7_28 ++ q41d7_29) ++ (q41d7_30 ++ (q41d7_31 ++ q41d7_32))) ++ ((q41d7_33 ++ q41d7_34) ++ (q41d7_35 ++ (q41d7_36 ++ q41d7_37))))))
theorem q41l7 : LevelN true q41T 7 q41d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l7_0 q41l7_1) (LevelN_append q41l7_2 q41l7_3)) (LevelN_append (LevelN_append q41l7_4 q41l7_5) (LevelN_append q41l7_6 (LevelN_append q41l7_7 q41l7_8)))) (LevelN_append (LevelN_append (LevelN_append q41l7_9 q41l7_10) (LevelN_append q41l7_11 (LevelN_append q41l7_12 q41l7_13))) (LevelN_append (LevelN_append q41l7_14 q41l7_15) (LevelN_append q41l7_16 (LevelN_append q41l7_17 q41l7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l7_19 q41l7_20) (LevelN_append q41l7_21 q41l7_22)) (LevelN_append (LevelN_append q41l7_23 q41l7_24) (LevelN_append q41l7_25 (LevelN_append q41l7_26 q41l7_27)))) (LevelN_append (LevelN_append (LevelN_append q41l7_28 q41l7_29) (LevelN_append q41l7_30 (LevelN_append q41l7_31 q41l7_32))) (LevelN_append (LevelN_append q41l7_33 q41l7_34) (LevelN_append q41l7_35 (LevelN_append q41l7_36 q41l7_37))))))
def q41x7 := toC16 q41d7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n7 : 1619 = q41d7.length := by
  simp only [q41d7,List.length_append,q41d7_0,q41d7_1,q41d7_2,q41d7_3,q41d7_4,q41d7_5,q41d7_6,q41d7_7,q41d7_8,q41d7_9,q41d7_10,q41d7_11,q41d7_12,q41d7_13,q41d7_14,q41d7_15,q41d7_16,q41d7_17,q41d7_18,q41d7_19,q41d7_20,q41d7_21,q41d7_22,q41d7_23,q41d7_24,q41d7_25,q41d7_26,q41d7_27,q41d7_28,q41d7_29,q41d7_30,q41d7_31,q41d7_32,q41d7_33,q41d7_34,q41d7_35,q41d7_36,q41d7_37,wireMaskSize,wireBankSize] <;> rfl
def q41h8 : Array Nat := #[102463,2298975,2167935,331007,364863,496991,1152383,954815,70143,67112575,233215,7943,1025801,2369291,3318543,1974039,1647387,1418015,1186607,3843889,5580595,2204471,2334527,168831,398271,137183,1219567,466935,1386489,3714042,3353595,3155965,43007]
def q41d8_0 : List (List Nat) := maskRows q41W [0,5,1,2,3,11,4] [8671,4575,2015,1999,11727,3671,15167,1215,1211,7999,6463,2239,9151,1791,2431,3583,2175]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_0 : LevelN true q41T 8 q41d8_0 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x17777785b5ddddddebbbbbbbbbbd77777,0x2eeefaeeef616eb6da14d0a616f85c217185cb6173d,0x1dddfbefbe777b6ddbb0ba6eeeedb6df5,0xdb0badf6dd85db706ee0c1bb7ff6dfafff7777e,0x7efbedddd777aeeeeeef429a683bbd,0xfadb0bbdf6eee0dc1bb7ff6dfaffddddde1787,0x5debbbbbbc2f2eeeeeeeeff3bbd85eadb617b,0x30be42fb0bf6c2ffbbbbf7df7d6dbb76180dddddb6d,0x1ddddfbefbedddd777778605dddde182777777,0x5ddfa1837777777777e77777d77778612de,0x52185e861ba187486221890ef2027b618addddfba03be4862ed,0x1c50c65b0c6c31d6e285dedd863f7777ebf5777ddddd,0x1ddd4fb14076901de2fb77706e0ddfbff8a03b80ee03bc5ffddd,0x1d777778641dddde19177777860dddddf5ddde192,0x36c3270ca430d01ec311b0caeeeefd01dc077f432d6197bb0cc6eeefd7e,0xdddddfa03b80efedddd77f3bbfbdef7bdef7bde,0x3ef7bdef79dddde199777777777777866aded,0x619bddddfe7407ddb0ce6eeeff2fd77775dddde19d7,0x5ddde19e777777777d77777801a19fb61a086861a2868e1a4d,0x61a5ddddfa00680ffe869ac34f761a8ddddfafd77777e86a61aa,0x1fb7775dc1dc21ab777777777777777777,0x177777249249d3bbba49210d600050,0x100e000e0000d86b40003740014000a004,0x1bd761aeddddfd5577775393f6eee80050,0x80435e0010d80007000680068004080000a777,0x185b5dde17877778606190777748665ddf5ddf5ddde041,0x30cebbbbfe804870d89b6986c910c367d0da14d86d761b6ddd,0x3bbbbbfbf1810550209fc961b7bb0dc6eeefebf5ddd,0xea63a7edddd707000000000000000077,0x17777777777777777774b0dcdd86eb7777f5,0xfd7777531d3f6eeebb83bbbbd7707777,0xbbbbbbbebbbbbbdb68437600000521bccd4,0xec37bbbbbfbefbf3bbdb6edddddb6d0e0,0x80437c0001b0df80006e80028003e00dddd4,0x3f27edddd70700020015ddc00280050,0x201a001a0014002bb83bd777777860a1917,0x17777777777fa19e7777b6d4870335361c1dddd,0x7f7df7eb6ddbbbbb6dbbbba9f27edddd,0x17707777785e5ddddddfde77077777d777,0x1777cdb793a1c2e4870c21c4000003b0e2eeeefeecd,0x3f921c6b0e3c391421c900000bb0e56eeefebf5777dd,0x77531d3f0680068002800204400dddd7070,0x40080070005000872dddc000374000361cc,0x200102280029dc1ddddddfa1837777777777,0x17777eb793bb93b7b7777f777e4ebd0e6d,0x761ceddddfd7ebbbba9c9fb777497ae030,0xbd701851db616eb6c2f56c3090c95bd0cd55dcad,0xfd0cfdaa8081eb80c1eb80c293470d8db6dcd,0xdeb95cafd5569290e78d0790b72ddcbf7df7e,0x26d238740797df5a6c3a25dc801002ee49,0x1a78a13bba72112a87489fdf134db6d,0x37a193b7baaee56aa1a0b54a24d30d95b6d,0xf5eb95caaaa893789255692fe704,0x83a387811070b78e17bf0d218544f786cc350f1e1a1c7,0xe3abf8e8e080e8e08084a220d06888883,0x141a2931d1392d874c94dd12263c3a889fbe1f1,0x2887870eaf7763a43ac3ce4a1c2c2e18585f3d85e861bbbde,0x28530acd024ab0aa86894a52892861b3c2c379858703b37a1c2e,0x1eee72e041cb810c2c0938581254a528a1249,0x9875c9b0ec4093c55c442d3ba7f151]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_1 : List (List Nat) := maskRows q41W [11,1,0,2,3,5,4] [3199,3327,991,4479,1407,1503,8639,4543,1983,1967,11711,11695,3639,1727,8767,3775]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_1 : LevelN true q41T 8 q41d8_1 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x3cefe00400f3bf3bf0070073ba20ede,0x4916ef7ee1fe251070b88e17df0fa187eef786cc3,0x150e04a868c635406084a743683cd1e6f7770c631ab346a,0x284a77743b23812cc0990ed177200400bb9269,0x30ed9427774884547f128604c85ca04c85fbd0262431089e,0xfb3b36754098a86914a5289285204c4813111121c3444,0x7b3a674522921d0249439e1dc24aa1ddcea4dddd,0xeee0dc1a2dd8023776173ddd85ff777618a86577775a19b,0x3b8dbb026c34bbbbb8d8dbba2ddd16e9dddd86d61b6d,0xeec37bbbb0e0eeec38bbbbdbbb0276eeab77442cb2,0x8a1dee10b9421286723d0ea9e30ee28a8f650eff2b2,0xc09cae813b956d47f3d48781ebdf7adb7d5218b,0x6df7ab3656fd0d35bfcfe54b511eb8203d,0x17040b6db521c6b53aa54a9510f14e,0x7b92da9bb9227d0f0a27efad4b6fc95de1e2,0x361e3c56177aef5de1e400879402bb8c91a5b72d,0x3b97efbefd6d4b6df5c50c65bef566cadfa1a7,0x1b7f901c5eb61b786e6db6d871e1c8b7a1cdb95cafd7e,0x1875a1d9877f24b6dbf7dbbbbb0046eeaf7772dddd,0x1b0ba6eeed8603777618f86637775a19cdc6ddfa1a8dddd,0x1c6c6dd86bb77761b886eb7772dddcb776eeedddd,0xc395bbb0e76eefdbbbf642cb2cb2b6d1c3b038777efbe,0x1fb7772cb2cb2cb2cadb6db7efbef9de16d777,0x1777aef5ddddddddddf5dddddec3cd6d,0x36c3774d0a61e787a21e987ab61ebddddfbefbe777b6d,0x76ec3d9bbbbb6db7adb0f6dbb761eeddddd,0x3bbb556dfadddddfbefbedddd7af429,0x69b5ddef5b61efb777777776aadbf5,0x1aef0bc3bbd77777787c21f177777777777fa1f27,0x5ddec3e76db0fa43eb0fb43efb0fc6eeefdf7df5b6edd,0x187e777776db77777efbefb7775de18177777,0x187c1ddddddfa1fa77e77777d77777787eedee,0x187f3a1fde87fba1ff88021c4e3100871d880b7777ee80efba203b6204,0x18816d881a207b620887bedd88277777ebf5777dddddd,0x777be80ee03be80efefb77777777e5407701dc07701dfcadddd,0x1778641dddde1f17787e9ddddf5ddddde20ab620b88321fd,0x188361ffd883b7777e80ee03bfa20fb1085d88477777ebf5dddd,0x1fa03b80efedddd7e740e287b93adb7a212777,0x3bbbbbbbbbdb109a77407c9dca7747777777,0x17e87e9ddddddddddddfade4eeeee4ede,0x77777bbb93ade8852dd88577777ebf5dddd,0x777753ba03e4eefb7775e1fa7eeeeeb6216ddd,0x776217e80fbbe778665ddddddddddddde218b7b6219,0x77777ee80fbb621addddfafd77775de19d77777,0x187c9ddddddddddf5de006886ed887221d887a21f88836221dddd,0x7e801a222fa223b1125d88977777ebf5ddddfa226889fedddd,0x1ae386eeb8c070d8c09f6c3cd6c3e761fb882af443172b95fa21b,0x6aa050b6927ba22888a47115770e22b1445996e5028ee8c4a,0x2a81420501c0a4a5136d27a22d3c622e1c45e728144a8c0a0a,0x30281eb1185ca231b940a3557ebd970fa050e52b21a8d,0x26db4d31195b6db6db6db69349,0x49249249249249269b6db6d,0xdb6da4f4466493d11a124e511a9d27749,0x25449513dddddddca52955eda15ed,0x3028926db11b5b7adb776edb9446f6dfad,0xd55b029db6db6db6db6db6db69,0x124de3c7288e0e5915151b6db6db6d,0xdbd9765df7295964a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_2 : List (List Nat) := maskRows q41W [1,0,3,2,5,11,4,117] [4671,6975,4159,6207,6463,1839,8767,9279,2623,28223,2863,3551,7647,1999,44127,78175,66911]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_2 : LevelN true q41T 8 q41d8_2 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x24c47311d1249814493c49e249dd3a48a23b,0x924aa23c2495400c61b236db7a20bbdd72b95,0x5510e55289249a78924924924951,0x7af5ca23db940a955557bbbbbbb94a5291fa1c4,0x3ce808883879c70fa2743f9c9c3cf9c6a815621d1aa055eee,0xa7754bd11f1253bb537849ddd02ac47e9ddca,0x1801ba22d3c789eee27ba0568900f71ee3dd02a94,0x7bba24141c4859f3c0ac3540ab02aa93939393959c6a30d99,0x38587a30b0faf743fbddc62433122616049c2c092a5443ca5289249,0x78924924924924f77718914924d,0x6057891a0498126057815d4a528f1eeeeee5777122891ce9,0x9dd24a892a254a52b9fbb839fbbba22a,0x1ebd7b893c2ededeee57774095ddd0da70e1e9,0x11c3eddd0ff7770c631aa04a887c6a812b8f1ee249ee,0x78f71e3c7bbba248e1c493025c09702c0d50254094aeeeee,0x3ddca812c6a2624a892c9249a4989309e249d,0x3a7491449a495125450c0990f540990fba743ffc9d02667,0x1cf02b295110294a311712492493c4c0ad1271249,0x924a8a77240ad127e7cf02b40aca52949c9c9ca4ee,0x2a5295a2d1436b0db4011b0f5ec3f1b101441dbd10cec09d110eaa04eddd,0x1144591280a251894ba253172a04e12a22f311c1e8900f189394547a254,0xc4abca813a04e57409dca444afd12b574eb6dbd101d4,0x1eb95cafd111dfa0594ee3dc87ade4eeee4e,0x1eeeeeeeeeee816ada9dda9bc24eee81662574,0x3ddca801adeeeb728962e502b5fafd539393a0594,0x3ddf6502b656c0b76db6db6d7b6bdb6d,0x6db6db6dbdddd6259b12d536d3625bca254e,0x3965df77dd6f5b6db6db6db6db02d5,0x7b2ecbbeefadca25cbb6eedb556dfadcb2,0x1cb2af12ec4bd12fc3df5e26088ab8f18986262eeeb6c0b42cb72d,0x181685f2a05c817605c8173e5436f0dcc0bd6db62048816f442972b95fa224,0xdfa05c88c2dee8907ba248e816a255eca05aefba05ceeeb6de,0x72898ee502d5fafd7b2e815ba05c8173a05cfbeca05acabdb6264,0x36daef6d34deb6dbd6dbbb76d,0x728996dbf5b556a5b6db6db6db6d,0x36db6d4ee4eeeeeeeeeeb6db7ad,0xdb6db6a727272765965943710dd4011b96e5b61ec,0xed87e7620988476215886b7e88977e817c511665944cc288c6d88f6242891a249893fe,0xc0bf02ffdbba2c8597d90b28962c4c77ebf5fa05f817fe7070,0x349233027d34d253b9062899f47ba2fca57e,0x249349254334f1e24713412bc215151,0x8e04b7007a6989a49bd52ddddb944d5557f5,0x249a6053269249a69e3c4e513592b59,0x2a2a36e8b45ba774930041802373ee7deded,0xab55bbbbbba2899ffc2ff44d9dddca5295bba49,0x9249249313692626e24b1278938c49,0x5471bbbb94a52bbbb821ac0000070007000,0x800000000000000000f085ed2e3269,0x943c471369ca0613f8a880027a06289bc713827871388a272,0x3960ca061c18062fdff818a0631c0c7fbfe96273b944e9728186febf5,0x2992674c74fdfb21fe07000007b4b97b8400,0x85f589d6dbeb6dc182e0b5713b5ffdfadbff0,0x34000000000000000000000293494,0x4f15c4dc56b3f8a8db6db6db6da8b4,0xad3e4fdf96bfc0e00000e9e2e5d3c9138254,0x1a88000824c0981113fe8898e9ff0e000000,0x20000000000000001c78a1284f71e,0x3c7f1e2888913ba6789e33e7cf9ff63e3fe44444444,0x7f63e3fe]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_3 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,170,117] [53023,9407,2751,2975,67135,67391,78399,67615,2415,3455,1887,2687,2911,11071,5951,16959,1922095]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_3 : LevelN true q41T 8 q41d8_3 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x210d6800000000000000000000b01dc1b1341,0x189aca1e3f8a88a272ce2cf13ca67127ece2fc913d44f69fa064,0x6064fc98e9fada95205b7070b78d3dd6dbe,0x513c9627c0a16d0a09944f4c8cc9fc4f92a5,0x36db52dca27ddbbb7f5fab803f13d892270,0x1400400c3489f912d16e8bf63e3febd511205e44,0x36a77744e76a27bc88913bf933c4f6c8cc9fc4c74,0x14b5227fcf8e9bb0d76ee7fef3c011fdc011b96e5b76ee7d,0x1cfbf6fdbba2899f2ca28010ed819f3c0ce3cff40ce3f85fd8a272,0x725e5fdae281108713a5b6e7fef3b67fef3c4f19dbec6cffd8e068,0x3f636ee8b2165f642cb3d89fefd7ebf40d19fe77777,0xc504eeeeeeeeeeeeeeeeeeeeeeeeef49,0xd26e1085a438f1d8a0f77754545dded,0x6ddbbbbb6db7d6d8a12fb6ec50bb8377060,0x1ddbffb6fd7ffbbbbdf72b7775dddde28677,0x2eeeeeeeeeeeeeeeeeeeeeeef70842d,0x4852693c78ec50fbbbaa2a2eef7d6d,0x6288bedbb144ee0ddc18376ffedbf5ffdb6edd,0xeeedb6eeeef7dcadddd77777e77777,0x5ddddddddddddddddddddf8d284f1,0x94f10ef10dedddde3c53af45157bade,0x31445bb145eeeeaafd5ddf7775393b77706e0,0x777bffd034f777ff7775dddde28c7777777777,0x2eeeeefb837706c51a69e3c545476289dddd,0x777777777ac51d557ebd035729dc21ab770777,0x31413bbc50ceefceee8eeefb0043bbbec518eeea7,0xbbfe7770000000000000000249249,0x3a777749252f5d8a3f7777f555dddd4e,0xa7edddd360512389a4934d3c7895e109ca28d,0x12a2a7070269a494ee41e42dcb772fca,0x2afc4d3c492ab7776009dd1401bba7776283d,0x776287dddeddd6dc6d56eee36eeeeeeeee9,0x1ddddddddddddddd10b2c851487777294a51,0x1249e249249eeee5294aeeeeaef148d,0x6292c56288aeee00fc4f25b72ddcbf7df7eb605a,0x1a96dbebd1455bef5accd728a3afd7f96de,0x6deeee4b6dbf76eec013bb006eeeeae293ddd,0x7728a27776eeedddd8a2f775b71b7edddc6ddd,0x3bbb147eeeeeeeeeeeeeeeee42cb2cb2b6d,0x11c0ce3819fefbefb7772cb2cb2cb2cadb6db7efbe,0xfc140000280000003d000700000000,0x21400000002c5296db5e9af4a452b14b22e297,0xad6b5fefbefc0016db14c5b6db57035db6d,0x1fadbef5b6c53314d5f5ab8a6ee0b7060b6ffed,0x1bf5ffa2d169f27efcb5fe070000078a700021af0,0x1000000008a7000000229d00000000081b02bd,0x1314f18189c0013d031453f15045429e81b45960cb040c42fdff818a2a281b22a3,0x606281b3f40d9ffffc549152db153453c9153c5509036c553965036c0dbfa06c81b3f258aaa2ab,0x18ab2e5156dcf940db9e06dbfac0d9f40d95324ce98e9fbf65036fe0,0x186c0000022ae00000400000007400070000,0x10ce00000001157f4561c8889158a23a791d3d9e2b2,0xf67cfdfbb1ff2222222548a852e78acf3e7cf9ff63e3fe,0x1000444444c7444444c0981049ff4c7444fffe,0x71f1ff383bbb805000008ab800000000206e00,0x83bb97778ad1dc1dde2b57774777d777d77,0xbbc0df15b3bbbfe804876c56e915c0d362b9ddddfd0378ff25,0x315d5d8aef7777f5faeeeea63a7edddd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_4 : List (List Nat) := maskRows q41W [8,1,0,3,2,5,4] [4799,24639,12095,1791,8831,3839,2431,2175,3199,991,4735,1407,1503,5567,3007,8511,46911]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_4 : LevelN true q41T 8 q41d8_4 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0xbb83bb97778af1dc1ddde2bd8af9dddd22bf7777,0xec010eeefb1603bbc0e0eeff9ddc0000229c00000,0x10000d00001db160a458434d8b0f7777f7f43fc962c4,0xdd8b177777f5faeeeea63a7edddd7077770,0x200000800000000000eee5ddf9dde2c67,0xbbc58eee0eefaeefaeef8eeeffbade4444,0x3bdbbbbfbbbf254bb1646eeefebf5dddd44,0xa26eeebb83bb977747774777477077,0xbebbbebbba3bba3bb80000453a00001e0,0x400034000076f22226c593bbbbfbb1ff254,0x1bb1656eeefebf5dddd4444dddd24060e3,0xb8507af68c76294a38a922a5e8abc7c35ac6a81c86a7,0x8dc060e3701851c362691e68f37b347c318c6a,0x39a355a4a61e1a0c5165e8f745fbfa1fe36918ffa,0x231c0964d36db03118747bbbb25af25294aa69,0x49b6d72e041cb810bd7ae572aaaa,0x26924934da5109e8b309ca2cdd3ba7f1,0x54680577aef402bbd00a015de8c9,0x370ea5bbbb728b3afd7f136db6d1d8a9ba2b0,0x11f64b5e4afbe55b4d36db736f5cae57e,0xd55268f2b4da5dc801002ee4919,0x78a13bba4516792a8b409fdf89a6073b629eeee,0x1e81cd6b81d14a52a986c89315bc0e7160c0e7dddd03a7fbfd039a94a,0x5449a49545a303a1285229548a9d3de44480f7c861da,0x1466ce8a452186cc9315c24584888901ea2273970,0x483970219d33a291485092498b489b169e7,0x142a4228b534ee9fc545003cefcefe00e7,0x2e800801cee89876f122ddefdd8ff894e,0xa452c915479122b144f7919b3a63a293a1b42846834,0x14444ce99d1498e884a772618f3924421e0d,0xe0dddddcf98cc452f9f31988aa79b3c5659f31ccac6cc40ed9f30ac6,0x762d5166362d614011bb0dac36c4ee9d8ae73e6362c3cf98decf98d,0x3164f76ab3e63607752b7745165c5ae28b622d9e8b685ca81dc4a19,0x119e3c54547a2db8b739503bc0eeae81df9496db6d,0x352c555e44f050b68504b16ea33649f27f2d,0x1a96db6d4a8f5c283d70a152a54,0x3506698b6f2a96db6a5b945bdb776febf5,0x50030d22dfc49150a0061bba0020061bbe192344,0x368b745fb1f1ff225a896298a9155c5589ef22240f1e,0x1466ce98e9fcb0dbc37297a2ba48b11111207844481e33a674,0x38e98e898716e674b522e0cf8e99ffb803777442c9792c42,0xe7feedb60628ab73b678acf3ff79dbec6818a079cffdfd8dbb0dc43759ffb,0x77628fd8b872fef62e2cbfbd8aeeff7b162dfef62c8cffdec5959ffbd81ebe,0x3fdec0f7f7f628b2f2ca2e310ed8b473c5a63cff7f43fb774590b2,0x1fb21659ec5c17ebf5fbfacff0050000008b90022e40,0x40000000206b00008b962e6b62e78ba22e98af29af174148baa2eb,0xa40d717665940d7035fefebfafc000962ed8bba2efb945e173e5035e781aefe,0x3607cfa07ca9178a45e562f38bd22f58bda2f7a9945f1035c5f377281af6008b035fe,0x7f581f3e81f2fe4c933a63a7efd97f5f8022e40086bc0022e40,0x100008be800000000206c0008bede062317e1818a2b40004,0x14818a2fd8bfa2ff4481b606dcfb9f606281b7f7e818a30081b2301818a06cfd0367e804a3028c0e062,0x1818a3048bf123058c19206d8c1f3e781b606dfdfd7f5f920628c223098c29206d8c2f3e7cf036e7,0x606d818bf40c503640c50367e4ce99d31d3f7ecffd7e0086c0000022fa0,0x2000008008000019c000230ce8c379111230e44,0x510a3a1cf187f67cfdfbb1ff222222245e6917fa267,0xc6219f3e7cffb1f1ff00022222263a222226a6a67,0x28898e889fbf63e3fe00400e000000040000,0x400000011d0a14e4448c45112312000444d,0x29a99d1131d113f77772222727777777ee,0x1efc88899e313cf9f3e7fd8f8ff91111131d113f63e3fe]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_5 : List (List Nat) := maskRows q41W [1,0,3,2,8,5] [895,4415,1919,1215,1791,1087,1599,1663,479,2239,2367,703,7103,735,285935,4632943]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_5 : LevelN true q41T 8 q41d8_5 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x46038af060371c3630288e2e58b9871814607d1860f86318d503e8d43,0x318a40a649e48c563161c62fc838c6204f8c647a3813f60081c0fcafd03ec0fa3,0x30392bf1318d0e314278f11c6364702795181f5503e9e8c7231de,0x238c7a04b812e04f1aa07d81f55d025f0fa07de52a04b1a8d30315b0311,0xc63e623aeeee818b2ca07f5294a2631a249249249,0x924924930299ebd728c82e503fd5555252321,0x2493d191124c0ff1919d27600824fe24a89ee,0x1eeeeee5294aa038ad2b8c0718a409e49a9192464b6326,0x3c96053ca053d8022ee5193c1011945fdf4103608257eb68ec5cf6062,0x18c13a30d1f0f2c86a81886a1c628493194f1e238ca8e50299,0x54547ac657728cb2e5029d55faf65c3efeb94ac86a,0x12632d88c8924c09e49e24a124ec010749820e32e,0x2492a8cbc927f402461b23039c5d1039c5f9dddd039ffbfd03a294a,0xa892498ca4924924924951eeee81d2330,0x7fdfe81d20745294aeeeeeeee5294a4044404744,0x1e44444444444444444444e4448cc5112332,0x92511353533a22263c6668889fa012e3c494,0xa213dc7b8f1e2888919a2678cd73e7cf9d58f8ea,0x51111111158f8ea30d9948ba923054e4480f50c66c624b4,0x73a674522892494249249249249,0x253b90c66e49263388212339cf9e08482114a528f14e4e,0x53949dc4c10919d1d27600824fe24a895294a,0xa07773a02227462fddd19377127a085ededee,0xf7eeee821bbf74369c9175a460c891872272674ce98e8ae,0x278a2124a771ee3c78a7774676838cf33e7,0x60851aa086821949c9c9c9cace351291221249319e9,0x498cf894249d8020e939e33f24a893f8a14,0x1444444444444444442492492509,0x492492511133c6819f3e7cea5294888888a4,0x5114a52a00880220088b561b586da009cc45d9988c1fa30fcc72a077cc2a00880220088d06319,0x31a146871a2468bd1a3468fca81de07654636632a3c78a8a8f46911a4f2a077,0x60775740efca44e404440444444444444444,0x511111110a721eeee4444e4eeeeeee,0x1eee44817911111353533a22263c6948889fa0124,0xc696888899e34ccf9f3e7c7c7c7c7444444c7444c7c7c7c7,0x1b6a58bb6c0c518422222058bce861c69a992674c74fa31c,0x1b793b9234e8d3e9b19371816e348eca05befbbfae48d2d30e350,0x352a2651a8dca05bbf5fae1c0bd1a826499d31d3eca352816e353,0x1bb940b7b0045821fefd6088fa089bfbecbfac9030e354c38bfd030e317,0x78f18d56356444c38d4205bc3817b3ee7d817a08ac7fd045c11987045e3fe86de1b9,0x1816922ee8bbd23098c2920784481e1133a674c74c78c77a32be48cd3ba33b,0x14817a349ecf02f763f4117c89871a8246ae902f46b19f3c0bd02f63c117045e3a67,0x14ce98f045a41178f8f9e05ec7a08891acd44400a8869,0x29d5205b444a889b0045d44cf1ad544c7a89fad,0xd4b51111111111113ade4444eeeee,0x7bbbb912a246ae9946b772cf7ebf544444444,0x7ecb1f286e21ba8027fb8d73fb8d77fb8bc3fb8c2ffb8c43fb8c4ffb81effb81ea35e8c6635f8d823618d8a31e,0x18c8232c8cc23358ce633c8d0207a81ee07b81ea00880220088d8e3648d9636681ea07b81e607a8d323518d6235b81ea07b81ee07a,0x607a81ee07b81e9ddddddcbbbbbbbbbb90777777,0xbbbbbbbbbbbbb98d9c9249274eeee9,0x4924093481f1278fb4ec6d1b8377060d,0x74ffc92a3ffebd76369dddd5555ddddeee,0x3dbbbaeeeeef15a383bbbb8c29b606201fa36a,0x31b58e36c8db7dbbb83706efdff818a08d1c11bf7fdddddddde2b4,0x5de36e777778dbddddddddde08d7771c6e16c6e31b90e373,0x471ba6c6ebbbbbf7f43fa376b1bbdd8de37777ebf5dddd,0x1fbfafebedddd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_6 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,19,61] [23615,12087,239,4463,3455,4735,7039,4223,6271,6527,1887,8831,2687,2911,3519,4799,29247,94015]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_6 : LevelN true q41T 8 q41d8_6 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x5dddde2b5777777777777777777777777,0x5de379b637a4c51bde248df237d8dfb11c51b646fe76380ddddfbfafebe,0xa470371470560620be40bed8e0f7777ebf5777ddd,0x1d4c498b77706e0ddfbff8a08e818a08ec5ffdddd77777,0x62b677777777777777778e12d8e163868e1e3888e27638addd,0x77e8e2e38cfa38db1c75d8e3f7777ebf5ddddfa3908e47eddd,0x1d777778db9dc1dc2392777777777d777777,0xdb684726000091ca472a9b1cb6eeefefbefceef6d,0x6edddddb6d00008e5c00000000003e0d,0x1ddd4f93f6eeebbbbbc6deee0eeeeeefe77,0x1077777d7777778e62d8e65239a8e6e39c48e74239e0000d,0x31cfeeeefefebfafc91d058e863a2a00001763a3ddddfd7e,0x35ddf777531d3f00000000411e1bbbb6bd,0x5c060e5c061698d9cd1c6e16d8de6f55dcad,0xfd1c25aa8081c060f5c28edb6398bf5b47523a4,0x8d0790b72ddcbf7df7eb68c797df5a5de29e00,0x48057778e94002bbda3a91d3474e9965bbb1d4642,0xfe8ea7e8eabefbf7d6da49b1b8c6e56d8deaf55dcad,0x3f470b6a9562b7b6d8e66fd476d8eaf2fbeb1d65b72,0xc1217e1a3f9c691d6ba3a7bc324689e44f6766,0x1cea1e3c70d8f8eafe38203a380d110688898e834,0x296d48eba3af444dd12263c76089fbe1a220f3a47623,0x73e170b852637344f617146f78b0bef3e15e06225cbc0c51d9476785,0x59a04956160918e1f0b8552b0b15c2472985480f639a8e6f0b01ebe15c1c23b40,0x30496146834448ed60498edac74f63b7812463824a0928ee042d8127745fbfa,0x1febf6277e1f621c6d9cee37701803a20ed8ee4785,0x8b745fbfa1fe18c648d13d8b1786cc350e0938e2063,0xaa03018d23951a47383824c6831a0c71dd47763812fcee90314779e4,0x1f23bba00023ba6152d8ef511137750424c7,0xa7e8131204c2637444f409891be227bd9d9b3aa04cc78e271f1d4a,0x604c444813111239d444c7441a477d9e3bfcf8e9bbbbba2,0x77745bba7776375dd805f776380ddd6dc6dd825238ad,0x77771b1b7777777762b9dd8e5b77777639fddddd,0x304aeeeeee88590b210a3c08f04421084210879651d58e3b5,0x11c77c38254704ac785947879412b9412b9412b04ac12b04adb7ac6ecfe7040,0x5eb8782df548e06df7ab3656fd1c6dbfcfe54,0x170407ae16db523a0b52a47883448eea3c2c92d,0x1a9bb9227d1e2a27efad4b6dfbe4aefe004,0x403ceef1e30005771c78f1d38d2db96ee5fbefbf5,0x6deb1bbdbeb8a382b7deacd95bf471d6ff2038b15d5,0x1b6d8e863a2b7eb63ac8ec63bb8f0f24b6dbf5fbedddd,0x3bb1b4eeec6f1bbb83706e5bb7776383ddd6dc6dd,0x1fa38fddddc6c6ddddd8aef757bbbbb77777763a3,0x3bbbbbf6eee425af2cadb471db8e3bffbefbeddd,0x725e4bc9792edb6db7efbef9eb8386685cd,0x1b6db6aedcdb9b63c84c3c34cd5c793abdd5fefbe,0x3fadb9a334e6afefadb7ac7956ae3cbb5784aa,0x1bf5781cc002bbdb9b63ccb1e6a61e1a2d7bbb1e72e3cf,0x3fa3d0fa3d1fbefdfac0e76db6d5e6db63d234c7a6bfbe,0xdb571ea5bd63d5b571eb5ab808aaafd41e1bb7000,0x5c00021bb000000008e4c00000000209600000,0x8000000f095ebc7a453d1ebc7b038f653c38f6851edaf02e096,0x38300c5fbff04bc12e3825ff7fc76db1e92247b83441c7bab5c12c3,0xfe825e0971c12ff92c7bd571efd5c12d7f5faa2d33a63a7efcb,0x23fc0e00000005dc00092e5ce10f8f1,0x24f89270603809147c07fe5449ff8100000,0x100000000000000000249a4a1249,0x9249249514bd571f0d5c1317f5554e4e4,0xf27efca57e]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_7 : List (List Nat) := maskRows q41W [1,0,2,4,3,5,36,61] [4287,6335,1951,2751,2975,27455,33311,94271,21567,8511,8495,49455,18719,12919,3455,4735,7039,4223,6271]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_7 : LevelN true q41T 8 q41d8_7 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0xc378891ca2222223e1b838206748f70a144c3444,0x31f167c2a47c770ec7c99fc89e4c38f940821208099e3e66,0x51991498e89878e98628f9f73ee8bf63e3fe700744,0xe1db1f46248f6500100393b0d05ba2fd8f8ffb3512395,0x511133a0ca14c344cdce344c3cdce9ef22247d3e,0x14cf1f5323322931d363eb168b31b0dee7dcf98dd8e5b772,0x1cc6500be6373ee7dcfb9f77451e4ad71f647da216623db5e6162cd,0xc7dd988fbc51f80b38a099141339ab5c7a79b1eeacaf319a73c7c59b9f36099cd,0x6099dddceb8fc5704cae0995e765e633c7e4b6cc632f3198826978d9e099,0x39e0997007c38fcf0f352e1d8fd2d5eeaff7df7ea96d,0x1b6db523deb7930e3f15da96db7d6d4be,0x1f55c7ead59aff2fd7e4db76ff7b6ed5eed,0xeedb6ddbb76ed5c792b5ad76db63d4b1efd,0x6db63e1cf1f266e7fbefbeddddddd5ad6b5ad6bdd,0x76db6db6b5b63f6ad71adbf5c6fbefbe0,0x1700000748f650a1444f57ae9e00041260,0x2981113fe8898e9ff086f8000023970000000000,0x4338000000047956c7aa88891f4a678fc96bcf9ff63e3fe,0xa5a96ae3f6abcf7f5faa2222263a227e5e3fe,0x210df8000000000000000000047976c7ac28f6d6b,0x18fdc491f347d49fa09b826ff2f05dc1a963f5bfafd51624fcb,0x22fc98e9f9ddddddcbbbbbbbbbb907777,0x2eeeeeeeeeeeeeee4934924e9ddd,0x3a492a2708408127c49e3ed3b1fc6e0d,0x1dc18374ffc92a3ffebd763f9dddd5555ddd,0x1deeeedddd7777777778af01ddddddde2bc7,0xbbbbc7f4eeeeeeeefaeeeeeee3c250a11fd9,0x47e8ff23fd1c7fd1fffb6400d9007706ee0c1bbf7fe09c8270704e7dff1d,0x6db1fd8e4021c807b2026eeefd04e413838273e9016c80d76407dddd,0x7ebf5ddddfa09c8273edddd777778af5dddde40877,0x17777777777777777777d77779026d9029240b,0xe290331481a9207481f2086238a3fe9044ec825bbbbf413b04efc9209db8a414,0x36a7a862f50d90577777ebf5777ddddddd,0x1d4fb1413a904ee2fb77706e0ddfbff8a09d827609dc5ffdddd7,0x177778af9dddde416777777777d7777905ed9062419,0x641a906e41cd90777777e827609dfa413b20a5d907b7777ebf5ddd,0x77e827609dfb7775dddde2bf777777777777777,0x17907edef7bded90837777f9d04f77bdef6c843bbbbfc,0x6fd7def7bdef7b7775dddde2c0777777777,0x5dddddde422b6423d900777764249096426909fe827e09ffb706ee0,0x76428b214dfafd777777777e827e09ff9dc239277777,0x18fe9dc1dde4089059dddddddddddfe77700000,0x35ddc00000000340002db5242a90ad3642cdd,0x777f7df7eb6ddbbbbb6dbbbba9f27edd,0x776da38f36923b6d9026417b7a41fb5784b572115,0x7eaa7ae0e030a3b6dabb475242d1a0d62,0x1d5eeaff7df7eb68c6bfbeb6c85d1e45b498feed,0x6d902a418b7bad5c0456ae423bf553c85e0015ded,0x23a921848628b5eeec864b17e90cfe90d3efbf7d62c1b6dab,0x23b6c86abfbeb21b5b570485f868fe71a486ee8e9e,0x3e192344f0d240b44f7b3e76661e7909158f8ea707,0x40683444ce88344b6a487121ca226e89131e43a4,0x14fdf0d11079d243b1e7c2e170a4c80489ec2e290331617de7,0x1c2be14972f8590f243dc2e1599b0b024c84aa82830aac2c585854490aa03d,0x180f5f0ae0e121f06160491a0d11243f8126440b218d910604918e0a18286442,0x442d8127745fbfafebf6277e1f621c7fdceee00e883,0x36c8863c28b745fbfa1fe18c648d13c3c5206e21fbc3,0x11b330c72132a0a21a8631a2485631a0c6831c8892228e04b]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_8 : List (List Nat) := maskRows q41W [1,0,3,2,4,5,49,36] [6591,1951,8895,2751,2975,133695,78911,94527,24175,3455,4735,4223,6271,1887,2687,2911,94783]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_8 : LevelN true q41T 8 q41d8_8 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x17f3c09892233a3a7bd026240984c80689e8131240e44f7b3e7,0x599a04ccf213ab1f1d4e80008ee9854b64474444dd,0xea08498e9fa04c48131111133a220d2448cf224e7c74dd,0x3bbbba2912b77745200eee9ddd901376014dddd904a41d,0xeeeeb4841b8db051eeee36eeee8b777762c3dddd,0x1dd90b377777777774425896214897226084210842,0x4435ae4351c87e3912070520e0a4913572272e0a45c148b82920a482920a4b6f5,0xc80b523f4b7d52413b7deb599aae428bf5fe5470,0xb85b6db51244f1a24889226ad2da9bab44fa450,0x513f7d6a5b6fdf225470071c8a32188d2dab,0x7757fbefbf5b7ac80d6fae29052df7ad666ab,0x190a6fd7f962c4b6db6aec86d21dc88b2272d2db6fd7e,0x1fb7777763f9ddd901f75700a6eddddd905641edddd6,0x6421dc6dfb7771b777762c5ddddd5eeeeeeddd,0xeeeeeeac4b5ad76da391047224fdf7df6eead6b,0xad6b5aedb6db7efbef8080000003970,0x100700000000000000000000000349,0x9249249249249724d2e7c49e,0x13e2729148e02706024ffc92a3ffb6db6d,0x1b6db53939393f7e52bf057700000070,0x2015e9b6bdf5914edbeb6e0b82e57ff7e,0xdb7fe1400000000002800005000000,0x200142db6d4915069948ab965965fbefbf5b6d,0x36db6db5324c93e4fdfb2cbf050000000,0x100000000700070000000000b6d444,0xa54a6da72915b2cb2cbf7df7eb6db6bdf5,0x2f7d6db6db68002222222254b82e0,0x1b6ffeda97fffb2cbf3b83bbbba3bd7777,0x170777777477700000aeee00001e000,0x100d0000b6d4444d915f7777f7df7eb6dd,0x377776db7777511137776d0183d70,0x483d71d34db6deb9b72abaabf570cd,0x20f5c2e6db6e6dfadb9b530f0d3372916372dd,0x72fdf7dfadb9b9b97df5a402bb97781cc01e0730,0x100aef6e6d4c3c34cb2ddd91672916bf48b7f48b9f7dfbf5,0x36073a49b6dbd6073b955d55fad81cedb6073,0x37eb9b6d91772fbeb948bd6a221322a2617c89e04,0x10a4810b87519b3a63a2a1c0444490a91203d447,0x386e0e08098e898688922fe79182e1d91873a61e3a618a462,0x3b9f745fb1f1ff20075b8ad400c377040074,0x530ed918f0d05ba2fd8f8ff911091a0fc89e466,0xe74c74566a22248568898e986899b9d30f373e598805042,0x3948c99f3190b3e63239ce522aeeee76ca456cf98c9b3e365052e7,0x1cc658da2d16c3839f73e63772cc6ec859b9f31b22be7dcf98d,0x305367ddd148b1965232c8cc2919c59c50530a0a6cdcb291773c8bf9b9f360a6cd,0x60a6cf948d19414d9414d967829b3c14c801e77aefe0074000,0x35df0e469c3cd4b6e5bb97efbefd6a54b6fad,0x6a5f7919aa54b52db6a40f16a54c391a32,0x52db6fc96dbfddb7fbb6e5706e0ddddd,0xd6b6ff75ae35b7eb8db6edfef6af6ddd,0x36eeddbfdedbb7edb7291616bcb2b6db22f67,0x3230e6e7fbefbedddc9792f25e4bb6db6dfbefbe,0x5ddddddcbbbbbbbbbb907777777777,0x5ddddddddddc927def7bded3bbba49,0x24c8d449a4f83def7bc1a7646bdc1bb8306e9,0x3ff24a8fffdef7b646cdddd5555f7bdef7bded,0x1ddd]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_9 : List (List Nat) := maskRows q41W [4,1,0,2,3,5,16,191] [95039,79167,79423,3519,1951,2975,3455,17535,7551,4735,4223,4207,6271,6511,4927,53311,1887]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_9 : LevelN true q41T 8 q41d8_9 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x1777777e7077777e91b6db7bbc1ef7bde0,0x777706e0ddefff77414fdff77777777e77777,0x2fe77777777777eb7bdef7bdededddde,0xf777bdef6c8ddbbbbfcbf5f7bdef7bdedddd7,0x5ddde2c67777777777777777777777777,0x17b6db237d36d3ef7bdb2386eeeff3bee777,0xfbdef7bdb77776db7c1ef7bde0dbb238ee0,0x3bb8306edffdb7ebfff7bdef7bdedddd7777,0xbbbbd91b69a6d777f07bdef78377706e0d,0x76ffedbf5ffbbbbbc58eeeeeeeeefe77777,0x5ddddddedb7def7b6472ddddfe77ddef7bde,0x3edbbbbb6dbef7bdef7bdbbbb6bd7a3,0x191cdebd1c8db49eb6dbd5772bf5538385,0xf5eb6debeeef0f216e5bb97efbefd6dee,0xf77d6eeeeee8b7745bba7777b776470dd,0x1d91cb75b71b60a8dddc6dddddddddedddddd6,0x3bbbbbbbbbba216590a474666610842eeee6,0xb33777733334153966726666dddddd91b377646e,0xeeeaf7772dddbbbb775b71b7edddc6ddd,0xeec591bbbbbbbbbadbbbbbbbb90b2cb2cad,0x6d6666fbefbeddd6666cb2cb26666b6d6,0x5999f35c1c33433736398cdbd7bbb3736deef66e2,0x323ae2cdf7879b23b66800c033736477cd148f1b9bba2fdfd66fee,0xdbd9b9a3cd91e48ce6c8f59b9bfd66c8f723e48fb736e6c15768d6b,0x46acd82b157ad7ae0e142dbd7ae5d6de,0x1bddc78f75b6db6db7deb7a47ef5818a47f,0x1201400d37292036eedfd7eb6e4b5e4afbe,0x153d000aef736df5c5240dbef5b680500,0x3736482b7776e5241dfafeb9b6db7af5cade,0xdcdcd1919cdcadb6db6dc96bc95f7ca7e0,0x100e77b7b37bdeeee9213c78f00100e81ce485e,0x3dbbbc2921bf77f5243f77efddd1ccc0e77af77415b039f5e,0xdeee81ce4883c78f777f5d244c9156073b245c15b6c15ab5c0e6a,0x607382b95c91cd27bc9ef7bde7e70704066f7bbde,0x7dc924614287dee6f62c5e92351248e923ef59241bc9e,0x3de6f37b17b13f381072e080cccca4c74e,0x2d248eb6eb7eec7fd9b0e1272407b01ec736901ea407bef7b0de4924,0x1e7480f73c15ecc901ee3a63a66f66f66c92701ea2407bd01efbdecd,0xc928cd057f63f66f407a8901ec92b24b77490924be6c930cd057e6e3c16105863e2,0x2f0c33a73a407b9d9931d203dc782c13364996682bfb1fa0b1ec76,0x39ace8001cefef62b7bbd01ef3b900400e7,0x176dd6fdd8bf7247389ef27bde66f77bdc924d14,0x94ee6f62926d1249ccd6f233332931d3cfef7bde,0x2efef407bef7bde9277de4f7bdef7bdef7921c34444,0xa473a8889ef79999999111337b379249e44446,0xc93ecccdfcec7e444469281999bf98f8ffc6666444,0x531d199981e1c470007000087100000000239e0,0x400038000020b2000000000001c8ed250d1d928a4a3,0x53d0c4c328ee374927bc3167c19f00c5fbff059c949059c94a382cff4167ff,0x1ff8e479e1f49109d249c919d24d2493c3929a0b2929fb3c165d0597ee82cc7059fe,0x29254495325549568392b33e782c87fa0b382cff2674ce98e9fbf671fe07,0x800000017700024d24c95a7c5cb9f1,0x92706038091495c7fe5449ff81000000000,0x20000000000000647a249249e24c1692579,0x4924925453b93364b0cf9e0b4cdfca57e4e4e4e,0xa7efca57ed92c45a2cc6c38bdb9f31b1cfe7dcf98dd6dd6,0xb3336e7dcfbba291e24b21496725a3496b25b09a4b710b3e6042cd,0x64b81416a282d737b379ba494e6927f364a6cc494fc73e638e624afcdecd,0xf3497325d497725e36624bdcf98cf98cc497d05ac16b05ac16bbbad05ab416b98c6cf98,0x73105b67c6]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_10 : List (List Nat) := maskRows q41W [4,1,0,2,5,3,93,16] [8863,9407,2751,2719,15167,37439,2991,95295,67903,95551,95807,3455,4735,4223,6271,1903,2687]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_10 : LevelN true q41T 8 q41d8_10 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x6c38c9513cfef79fdeb1d05b53def3333335,0x14a9ef497fef7a47bb7924a84444692e5999bf9d8fde,0x7d03c7bd7def7bdef7bde4b52d69301999bf97e,0xd66664444c746666a96fbd7def3d707,0x10a0cd8bd254a2766dbd25d37bd7d524c1b6dbe,0x1f56f5f581e1eb8507ae141999bf89f256,0xc985adbadfafd5d000313be2eecdf7afabbd,0x8020062776dd6fd8f8bf438e91d0a7bdebef7bde6,0xb7b162f495489d25db7bdebef4986926254a9262c98cdebe,0xb79bd8bd89999bf898e95d20784b263be293224c9c52424995e,0xfbd5ed4c520a3be26682df17f58beb0e425481e2c7456d,0x181e3def582e1992078a95247cb648981e24ab4481e207882e24bc6682e20b8,0x1fbfafebe818a078b52d81e32932d9a0b8bf5fae7664f92078c7,0x182e53e6fe9821c90000070007000000000000,0x10000000093324768188c0c5266c99c647db648a4923649b482ea4bdcb282ea0ba,0x7f7f5fd7e0004f40c4f5efa0ba165832c10310bf7fe062933e0bb9342062,0xc177fa0bbffffd2c983261c989729346e505d5fd60bbfa0bba992674c74,0x7f7ecbfafc0e00000015eda69b2690005f5,0x1aef5edf5b6e0c1705ab934effefd6dff85,0x40000280000000000500000000b6d,0x14923a49c45c97cb5ad7fbefbf5b6db262db6db6d,0x6dfaa2d169f27efcb5fed872b3ee7fef64d4cb72fef63a3,0x1bb7fbdd6dd66666dfb7e148f196526a8b36d922da490,0x1926335a4a0cd92b33ff79ffbcd92c3efeb37eddd6c84c2164b10b2,0x15fd90b269302c98d265b40c5268db9ffbb7ebf5ddd6fe9be,0xfd8d9ffb818a0bcfb19ddddddcbbbbbbbbbb9077,0xbbbbbbbbbbbbbbbbbbb924924a1d,0x277774924c9ac49a49f10207da764d7d,0xe0ddc18374ffc92a3ff4a9764d8dddd5555d,0x1ddd4444dddd7777777774077777777,0x51ddddd1ddddd1ddddf5ddddddd12d,0x6d493653c80809edddc1b83753fe98e889ff1d,0x1bc888889b26d6eeefdd8fc952ec9b7bbbbf5,0x1faeeeea2226eeebbbbba3bbbbbbd77,0xbbbbbbbbd777777777d7777b6db26e5,0x9b694444d93777777efbef9ddedb52ed,0x1ddddb6dbea142fb6ec9bdb8377060ddbff,0xdb7ebffdddd4444dddd777774777777,0x2eeeeeeeeeeeeeeeeeeeeef529b69,0x1b6d4444d937f7777efbef9ddefa850bed,0x77706e0ddbffb6a5ffdb6a5dbbbbb6d,0x1bbbba8889bbbb6bd7a347af46949,0x23b6db9b5772bf553d70701851db6d,0x7ae56f5f62c5e1e42dcb772fdf7dfadbc3cbe,0xfd6b97bc8f5e936d27adb6f55d,0xe57eaa7e000aef6f5f777bbb777b217e,0xf7d270777efaf5b6deb975b7bbbeb7dee,0x1424a22624c489e80f5f9c083970406666,0x2a4c49c9854f27bcfce0e080cdef77bdee6,0x3270deb27137bb17b985adbadfbb1ff3f382039,0xb8207bdc850a22624c489e66665262474,0x2001cefef62b7bbcdbadfbb17ee41a793de,0x2cdeef7b9bd886dbbbbba2ddd16ee9ddd,0xc9b5bbb26eeeec9bfbb00d6e36c17bbbb8dbbbba2dddd,0x762c9ddddd915f777775b777777442cb2149c6c2,0x226108421f65cddcc3e1f3652723415396672682f9a0a9,0x5eb8203d7040f7aa54b6a5b52fa0786,0xb3354a8e80015df1770fdebe6dd6fdf62,0x3faa5bebef337b149c8debef56c5e]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_11 : List (List Nat) := maskRows q41W [4,0,2,1,3,5,12,70] [20024095,96063,58687,79679,27711,41503,255,7615,4271,1951,2735,2975,53631,79999,68223,80255,7551,7543]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_11 : LevelN true q41T 8 q41d8_11 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0xeeeeeec9b1bbb26deeeaf7772dddbbbb77601a,0x3b8dbf6eee36eeeec595bbbbb96eeeeddddd,0x1dd6ddddc859659656dad2710dbefbefb775b2,0x726cb2cb26b5adb5be6f808000000397,0x2000e0000000000000000000000049,0x4fbdef7bc4924924993949349f3fbde,0x7de725a4e63809c18093ff24a8fffdef79a4e76,0x1666fca57ef7bdef7bde66660e770000007,0x1000e93a3af5eef3fbbdef7bceedcd274b6066,0x3830337efff77417ffbfe1c000000000000001e,0x4000000003bbbbdef77bdef3733337eee,0x7f7bdef49d5e693ad999bf417f05ffef7bdef7bde66660,0xd00000000000700070000000000000,0x10b6dbd64eca6da7def79a4ed6666fddf7e0,0x807bdef7afbcd5999afeb6df79dfdef5,0x7de76ad27736066c1819affedbf5fffbdef7bde,0x1f333303800003c9df27471e303149e0001e7f7bde,0x1f3b49e2d27936066c1819bf7fe06283020628303f7fc21cb000000,0x80000000780000000024f3bd7bbdef79a4f4,0x2cccdfbbfafdef7bdef349eacccdfbf5fafef7bde,0xfbdef3333000004398000000000001e000,0x100693a59999a4f26666f7bde666693dba4f7ef7bde,0xfee8307f7bdef7e83060c1fdef7bdd9a1c1d9b27c07070e4e8,0xf13dd6c9e76f72f09dc393dba0c2e53838775e,0x1bd6f77b37a4f9eef7b34527d6e6ee8bf7f59bfbade,0x3ddddd9bd27de6c157402f49f96da00e00f7ad,0xfaf49fb6fbd6eeedca4febf5fdd789eb6d,0x6dee5afbb293dfbee55ebd6dbd7bbbad,0x6df7a03df7bdef77bdef7bddef7bdef7bd061fbde,0x3dc9c9d01ea407a9cfce9ce9ccccdfc4c74eee,0x3def79b9999bbbbba4ffeeee69401999bf90624189fc,0x2dccccddddccccccd00d33334a0328133330a4e96,0x598b16e66693b599a4f4ddd6c66831599b1b45a2,0x77bb7bb73ee7dd66dd6dcfb9f774527d418c2831a503,0x59a5046661418c282fbbbb99b999bbbb9999a5056,0x182fa0c7831e0be6666f5f5744af87dddd2837bde6666,0xff3fac3fe7bd03c7bdef7a4eaf7afbdef7bdef7bde8323de,0x1f587352a40f16dacccd52a49f76f34a0acccdfc,0xf7f5cd283b3337f2fd599999a01a666939d99a4eb66,0x2ccb942199985279333566693d7775b19a0c9666c6d,0x61cecfb9ffbdcb72dbb7759b75b7edf8527d6594a122,0x39b6c194cd2803337dfd66fdbbacccdf642c9999a507,0x16fafd5999ada30a38dc2d85ead942a50bb7a50cab,0x372b7e9436d54041472873d7b476e6dfada3a3,0x32878e5101e42dcb772fbefbeb68c797df5b4728750,0x8c06318c79a31db6b8e0734c3c3418e511c879671fe,0x1fe87f86691da318ffa18ed3d9a3e18e51258d784,0x8d59a350e04bb68c292336db9b7ad5e12d,0x1ca513bf553d7b4728a51db72b474728a8e5161e42,0x3b96ee5f7df7d6d18f2fbeb463b5eda38a922a5,0x7a5171f0d6b1aa0cb1aa80c28e51418f3479a3cd1da3,0x3039a61e1a0c728c643cb38ff7f43fc3b4631ff431c0976d,0x1a49b28cdeb5784b5728d5faaadb6db6d,0x8e31424f4a363e1ae51c5ad6b5abef946d3651d1ca3c3,0x1947c6b94816b5ad7f7df7d6db6db84c16db6d,0x36db6dbf5b6db6db6db6db6d,0x1b6ca3b472908e5225ca46b5ad7f7df7d6db6db6d,0x36d5ad6bfbefbe5ad6b]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_12 : List (List Nat) := maskRows q41W [4,3,2,1,0,12,5] [2431,2415,40319,4095,4063,10495,10463,13439,1855,1823,8831,8815,8823,3583,2175,3199,3327,959,4479,4735]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_12 : LevelN true q41T 8 q41d8_12 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x939b292136525269e3c4af0848e52625529392a,0xc0416073b039923cd1e6d37bbba52883325295c198b808a0cc5294a,0x924d947492aeeee94a87295ffa0ccff419835294a249,0x1249c260249249249249248c6319,0x9249eeee1ffbfc35294a328e9eeee1ca59feff41983,0x15294a2492492492547bbbbbbb94a,0x152a8ef0d069ddc38337ba52de94ba52feee5f0fba0ce,0x6530ee540403eee1f4a63ddef0c729930d987fc83387fcee,0x11f7770c7025ca1f8728ae1c45118ae6e6dcdb9b290ca37dc3e94c478a533,0x3ddde94d20cf94d60b7833e0b7833e0cf83420d083420d0e94da521e18c66994de0cf83420d0,0x194e253994ea9b29dc19e318c706841a129e0e53d5c19ebc20d506841a0a873e229ee,0x1c38c5a3a4c390b70fb148eb8ba4f9c37c4189f0c20cfc382df0e0d0c383430e0cfe,0x651bee94fbba53fe95020d1ef62bde833e541e82de0cfe8343a0d0ee950b162,0xca87d2a241a58bdc7bd067ca8b05bc16f067c19f06841a106841a18a0cd94cfa0cfc5d8a0cfe,0x1c5068741a18a0b7951852a3e2c105bc19f83062141a1ffc506841a106862ffc19f05bc19f05bd,0x118ef778639523bb870678d6b1aa0d31a87863c318c63,0x7bb878a5331f4a9231ca94318e0cd18e0d31c1a9d2a58f863834c63,0x1812f13e18620c371ca9906af776294ce0cfc421e0c58062c5ff83520d4,0xe283520d4ff8e22aeec38c5c7863c3ec58b87863c31e18f0c7c3e,0xf7770e54de1c19bc3e1f762c5c3953a04b812e0cd1c1a906a41a906a762,0x3d8bb17621c0963812ef66ca9fdd6550e833e0cfa4f1b6551e,0x3ddcbc2770e552e835b9528824a2c9dd9bd29177777bdc3,0x3d2a4caa706bcaa8d06bb341affc835a0d6fe774a45dddddd06b74aab2ab41afc3,0x306b70c6318c439444621ca30388ac631c6303cd1e68f3479a3cd,0x11e68f0984c03955e558956655a956e55c957472af0e55f1c1b0383607291ca392944a592948e532,0x194d25351ca952a9caa8383660d88360706c41b306ccac12b0cac43948e52894b072b18e5641c1b106c0e0d8,0x60d99596566959e56883660d883620d983660d883620d910842144591338a2cb8c6451e48a458148f02,0x327d0a0da141b32b4cad5010cad72b64044295b452b70a0da141b38495be51c94a657095c657295ce0d9836a0da,0x1836657495d657695de0d9836a0da83660d9836a0da8366db69a4d318d5b6d,0x132bc134caf34932bd195efbbba5605cadeb5ad6b5294a,0x9b4924f1e2572be12b595151a7af5,0xd5cafb6ae0dbaaaaa7a57e27a57f2572c012bc2151,0xa8d1d1924924924debd5772aaaa,0x4d2658132c177770e5615ae0db1a94a51249249,0x1249249249249249249eeeeee,0x1ee5294ab6db6db49b6db6db6d,0xda49b2c1d9613a536952f972b12d6b5abef956db6d,0x1b6db6db6d369b4da69b7e3cb,0x797df7294b5a86834a3bc3e88b7bbbde1f41a23,0xf419b7de1f13e1f4a7dddef0c72b830d986a83706ae,0x3ddd6585bd2974a5e4f2f87dd06ecb0ddca8080f0c9ee,0x13ddc3e961c7025e1530a84e6f532c4139a6589947893e,0x7bbd2c51962e563837a571683799a0de5294a2651e2789249,0x12a94e89b2c641bdc55c472c692bc215151bc3bc3,0x3066fbbdd6fbbddc3ebd7bb891f2f95c3e,0x46834ee1f13e1f4a7fddef0c72b930d986a837c6a,0x4f0cf13dddc3e96387025939b2c793659032c8cb2449,0x699544f12bc2123964ca8aa04c4813121d03117139bd28f9,0x127ddde95920d795cda0d766835d4a5289947c927892a,0x6594835d5c3d1e607a3cc0c6318e22f24718d8f3479bd9a3e,0x559a350f082c20f00f098300c43948202124f34a6f2a08e54de6,0x2ac683820e11c1c0ac61e13083c24b2b2cb0e597966255c9577a5991f2a0e01a89,0x195f0729013c78a8c1c0a8380f4b352cdf2a0e083815d07072aa5,0x29dd736f48f7d6f7bd29d741a43e8334fbddde94e3a542e,0x7bde95960d795d1a0d766835ff907141c7fce3d2ce774a5a7adeeee,0x7ba0e3e8392de5f0fba0e39677b950105eeb2cf41af071c1c7071f5,0x1b6d8c72db6debec58bdd7a5665caeacb665ff3e,0x3f7f2dbc334cb34bfbebd6db6fd60e4b572cfd,0x35784aabf5]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_13 : List (List Nat) := maskRows q41W [2,1,0,5,4,3,67,12,92] [5311,56511,5815,79471,79407,75375,75311,14971,9341,3703,5247,5751,61023,60959,267839,351,319,287]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_13 : LevelN true q41T 8 q41d8_13 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x1b9b9b710e0cdf4aa3ee27dde1cb4065a132d10e548eeb46b,0x2b1aa0e58399552a446118ec8f927ddbdde94e714a878a555f7a56783925766,0x183919a0e4fe41cd072ff3ade961e58e966e0e4839a0e6eb7a5a383920e6839a0e6839ad,0x6cb496d9696cb4d2d3d27adbd6af096ae5a8bf555,0x36dbd6f5f777a5685caeecb665ff3efbf96dee,0x7bbeb6f5b7eba3feee8ffbb1188e8e31eabb95,0xdb6e6dcdbf5fada3c20b08bc0bc260c0314a55295c0443,0xb4a772a28e54e9559bec6839e0e81c1cff630f08b5ae5585cab23b2bedb652a,0xca563963072ca7d073c1ce3839fe5e1308358d7f2c6b967acb477ebf5,0xfd073c1cff124936da690b6db6db6d,0x6d26924924924924924934d,0xdb6db6db6d27a5a9249e96a892572d59,0x1d277492a24a89eeeeeeee5294a777,0x2ee0eeeeeeeeeeeeeeeeef2bc1a78f1d,0xcb59bbbaa2a3d65adbb2d76eeeaafd77777a0e9e,0x2adddd24926db4d2f6db6db6d,0x69349249249249249249a6d,0xdb6db6db69292d7924f4b60492b96c49,0x24ae0ea24fe24a89eeeeeeee5294a0000,0x20e00000000000000012bc9a50f183aa5b22b,0x30751fc5452cb67572da55c1d57f5faa2d33a63a7efcb,0x1ccfeb6d349a705b6db6db6da49,0x4924924db6db6db69249249,0x1249249249249249249eeeeee,0x1ee5294a249249a49c049249249,0x4924db6924936db6db6da69,0x6db6db6db6d249249249249,0x547bbbbbbb94a52b2ff652da9249392d791d,0x996b093a73065b2eeee5294a2b32db4adeb5ffa5b730111,0x30117777294a5132be124924f1249249,0x30109eeee5294a25a5b8249e96e4938c4951c6,0x7bbbadb789eeb2dd596eed5ad6b57df2af5,0x1b6cb5b6db2d9dbd6debdddd6f5b6ae5bc,0x1b6fbd6f4b7beab96f9ab35fe5fafdd6db6320,0x6db6db6dbb65aeb6edb65b4b6db6d,0x2b95bd6b5aecafb6db6c04560ca819e0ca819fefbefaaed5d,0xc042b5ad6b5ad76db6d96f2db6fd6d696fed,0x6d97025c1ad71adbf5c6fbefbe24926db6d,0x1b4d32d49249a65afb6db6d269249,0x4924924924926db4d36db6d,0xdb4f183afbbbbbbbbb895cb84492cc49,0x2a24a895294ab119929190db6fbdef33335,0x14a92bf1a7def79a5b82cc54547def79a5bf666,0x1655fafbdef7bdef7bccccc4924db6d,0x1b6972e40b90216db6da49249,0x49249249249b6d34db6db6d,0x34f183afbbbbbbb895cb867013830127fe49,0x151ffa94a55b6924db69e3eeeeeeee,0x3c4924db69a65aa24934cb616db6d,0x69349249249249249a6db6d,0x36da4ae5c42495c1d649512544a94a557,0x1e0e0afde249ef77adb7bc49e1760e,0x383bbbffddd07677fef13dd6db6f48fd6f75,0x15dcafd55c69ee27b89ee3dc78f1e,0x1eb7a5bdb572e055c1d7557ebddcbeee83afbba0ece,0x3dca52f32abd2e2de27a5bdb7a0ebe5f2ba0eceb11a1,0x4c5991915b6d5dcafd552bf9a60eb96e4ae0eb2a2a2b,0x19706ae0ebaabf552f32a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_14 : List (List Nat) := maskRows q41W [4,3,2,1,0,28,5] [14279199,17183,11391,11359,26975,48255,8127,8095,2431,2415,2423,3583,2175,3199,3327,959,4479,1407,1471,1924703]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_14 : LevelN true q41T 8 q41d8_14 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x124926db6db4d32d59249a65b1b6d,0x6db49a4924924924924926d,0x36da69b6db6d2b383bbb94a5289e,0x65c2249e971092a24a89eeeeb11a93166c6476d,0x36aee56480bd7eaa9600d22c05780f1e2a2a,0x12bc15782f596faaafd7962e52c4ae83b7956d,0x1b6519b6db6debdeb570775ab971afd7eb1925,0x1b6db6f518c64665c75db4db6dbf7cb,0x2b5ad5f7cab11b75c38c96db6e29206f49fb5f1057c3,0x42aee57ebf4a336f74b91dd2e4f4b9506af7b1419bde83ba5cbe,0x5707777dd077f75b8adef538bd6ae5ccab83bafd7e,0x36dbcbec5d8a0efe83bf1416e25e05e0c42fbff8a0ef83be0efc5ff,0x3f2f32baf42857b60d1b6db0775b6e0c1705,0x3572e6dffdfadbffb6db1935b6db6db6d,0x36db6deeee5cb9dcb5f7ddf75b6db6d,0xdb6db797cbec5d896b5aedb6f5b7a0ee,0x6fbdd6db599aae5cfbf5fe5eb6db6de,0x378f1eeeeb69b6db797cbefb95f75,0x1b6db6db28d5b6d5e0b6cb8d6d973edbf5,0x1b7eb6db193db6db6db6db6db6d,0x19742ae51c5ad6b1cba23974befbefadb6db6db6d,0x2b5ad6b5ad7f7df7d623789aac59d1945b6d5dcac90764fe,0x6fd7e946ad974c5845ae02114ba92eacbad2ebfd07841e1f2f055e0b2ec5,0xcbb37ebf512c4bf9625fd07841e1f532bddb6d24d,0x7af5ab808ad5cba755544d97689b4934f1,0x3c4ad64ae5db2552ee12afa9a4d3194db69,0xd947493c7895cbba4ad654547af5ab977ad,0x57078d555532ef9960adb4ca3a6f5eab83c6ae5d0aa,0x1aa249249249249249249249,0x4937af55dcaaaa89249249249e,0xf777777294a55b2f04b096da49b6db6d,0xdb6fd6d365e136d94769e3c56b2b9788aa5e3,0x957d6db6db6db6db6db6db6d,0xdb797cbefb94a5ad43441df787d06adebde,0x1f0f89f0fa5c8eef786366618e5d4541e43551dee,0x7bbbbadbd2f24bca4f2f87ddfd4bcddcaf864f1,0x3dc7872f3f774bd03812f0a8985947893eeef4bd2659283ce0f36,0xb34ba3079cbaaa52944e6f5349cd32f54a3c493c49,0x124cbd64d97b20f3e2ae2397b495aca8a8f5bee,0x1f70e0cdf5f5e1dee1f5b7bb891f2f95c3,0x7868831f13e1f4b93ddef0c6ccc31cbaca83d06ae,0x7864f713dddd2f70e04b97bccb1702622409928f927ddde,0x183d60f5666974a0f5975d4a5289cd97c09b4934cbe2789,0xad648e5f22a2a2737a51f249278c1eb2f9932fa41eaa,0xf2f72cc2f3196ac4380870605e01ca382c20e520c21279a5c7,0x1972d72e7732b1b3307b2e0f7563643c879447048e32ac96bcbb372,0x7959b9296b58e51c5cbeab97da5f797e25f9e97e87ca83dc6a1ca4049,0x132eef4bce78cbe6a2a3cb97ef94bccaba0f7e55b6de,0xde96eedbef75b7d6b3355cbb17ebfcbd6d,0x1b6f1e36f5eeeeeb6f2f97ddf4bf9dca,0x1fadeb6dfbeeebd6da3247d6d5ad6b,0x157df2adb6c1c96df7b15b7d6b3355cbb37e,0x6ff2c6576dbd65e897ba5fb5f5b6dfafdf5db6d,0x1bb6e12d5c04d6dad65ccb6b5c6bf5b71ad,0x6db1965b6db6db6db6ae51c5ad6bb6d,0x365dea397b072fa7df7df55d5ad6b5ad6bb6db6d,0x7efbef892400d97f4d724e69e284e59c9,0x39b2ff12a97fc9fdf892498e9607390be073eeee83e3fdfe81cd4a,0x152892629eb6073eeee83e16b81cd4a52893492a,0x198020f8]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_15 : List (List Nat) := maskRows q41W [1,0,3,2,5,4,17] [7775,7711,12671,12639,12575,22207,16831,5743,5679,3447,3383,1007,4735,1407,1519,24895,7359,5047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_15 : LevelN true q41T 8 q41d8_15 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x1265fd7249329212789284939e0f824983e2601,0x124954c04493fa0f92492660381ce42f81cfbbba0f8ff7fa073,0x54a52892499784924924924951eee,0x7a0f89813fdfe83e20f85294aeeeeeeee5294a0700000,0x400000000000000252432ed143c60f89814e783e0fe,0x4a8a4c0d303a41f130467cf07c41f1fa0f983e7f2674ce98e9fbf6782fbf1,0x1a05dcd97f49249a78f13bba72112a,0xcc124abe24926db6de982adeeabb9555,0x544936db7af5cae5555449a4955,0x1a4cbfa0492652524f127892774e922,0x3305924aa60c249541f44924db6de9836f75,0x72b95555124934924924924951,0x1ebd72983ae507dd5555eeeeeeee5294a7777,0xb83bbbbbbbbbbbbbbbbbca4a69e3c7660f,0x777754547acc2176611dddd55faeeeef41f5ca,0x77777b89ee8e9b0e430c3eeeee7e0e7e083f30e0b7c3,0x2ac383f55c78f13c4f789ef13dc7b8f1,0x1e3dddd30977777ba0cdef41f9309c16f05bc1f907e2a0fd83f5449e,0xf77777777760ec1c2efff41fbdddff5416f07e28b9,0x120040977249306913c4938301c048a614,0x27fe4aa615249ffffc92498e9f0e431c3ee9213bba0fec3,0x3fec35294a249249249249249eeee,0xc1fd30b7fbfd07f41fca5295dddddcaeee5294a24997fa601,0x124914c164926022c04ca4c49e24f124aa617,0x2492a83fc92499863fdfe98663a88f3a4329167bbb94a5289,0x4924924997889249254661a94a7fd0117fa022eee,0x3ca5295dddca5295dddc288ec98b3e32e108421479e2,0x322d7490c2e541fe250b01808b019498cbb678f151511612022,0x22808a022e986c5ca83fc4ae987261de541ff07faba0ffe5124cbff3011,0x493304cc18492652724f12789261008404926101,0xcc2e4abfe4924c7531e8486722df7774203feff4202a529449,0x9265e32492492492547bbba101987bfdfe8406101,0x54a52bbbbbbbb94a52a1d288f098b4232f8eaa3d190d245ce921e4e0e,0x18406100840210154c3f3102a52732ee1e3c61019884c20108095151e988a623e,0x3080cc490804201080c202a80a6625574201d080f4c4dca54201080a8e939898149,0x49d983c9809a02624938424f1258e312a98849,0x1271b1a627ff7fa628249263ab8f4e4359177bbb94a528c0446629,0x194a7fd3157fa022eeee5294a249265dd24924951,0x7bbb94a52bbbbaf5981adb6debeeef75,0x65a7ee666e5cc39ddf4c45ddfcfaf5b6dbd6de,0x9a7bbbebd6db57315dbd6ae62cb57011555,0x1faf13eef62e8337c7d607381cef712662de98bbbad,0xc204b5c206a841210555e4981d3acc216f41c9eee984bbbdeee,0x2ccdd0814c3bdd082cc47ddfc80e3ba3ac90da489eebd7bbbba105,0xf5bd317c2053184205081420bd766009813fb9822067feecc1db308db602212e022,0xe0c0bc1318ca522c24a55295e120676832a613819e6168329bec6841a61e841e624819e108fa108c6,0x71ac47b033d8b46330abb95b1ea5b22f5922ec1957ebf4c63294ad6b,0xcc64b98ce02294aa52bb6cbbd60ca819e0ca819fe819e108841a108f9701140450652e6345fcb,0x3995c195662b98be630bf58423e8422fd0844195f5b6d8cc6db6d,0x1af42bd0f7bde6666b6db2c2db6d83469,0x6da7def79a6356666fe77ddef7bdef7bd7de6,0x6b4c6cccccd6dbef7bdef7afbde6ad31bb606,0xb60c0cd7ff6dfafffdef7bdef79999a6387404,0x2131cbcc75066f1e331dc1abef7bdef7bdef7999b036066,0xff3ff084c213084c213fcffc3a711f27246651d7475e921c48729ef7bccccdfc4,0x38e92974a5fd2f24bcbdef7bcd31e33337f3a109ef7bdef79a63d,0x1698f99999bf9084c213fcf7bdef7bde6666875223f4e48cce3b0,0x1490e93def79999bf898e92c374bcddef4c7fef79a640666,0x5bf9d320f7bdef4c85e6990d999bf93224c8bfcf7bdef7bde6,0x1666]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_16 : List (List Nat) := maskRows q41W [1,0,2,5,3,4,15,26] [239,1975,2735,2999,21887,21855,21791,13951,13919,13855,6255,1911,9343,2687,5503,5439,30847,30783]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_16 : LevelN true q41T 8 q41d8_16 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0xfbd01efbde24924683424925999948a4,0x1f78fbdef7bc6646f7bdef7bca98ffdef78927de,0xf892492493323924b4c90cccca529449,0x124924b33336b661b59879c79fa1d5e89009e,0xf70f38f3b3332b38d4ccd81b03099b999a6356,0xb34c78496c666842a6406666c6c66661cae10630e0c699259a64a,0x2ccca83186ae3dd2f39259989e3dd08596666,0x3325b2a10b842d4cccd326224c9be993bd327f1e33287bde6666,0x7f90864219fcf7a078f7bd0eb44829c919a4762921da33337f131d3de,0xc21bef5f7bdef7bdef7a10c990bdef7a587e97a39a64b6666,0x1fe74219cd328b3337f210c8433f8ccccdadfdb6b30e242ce3,0x39e3351e71e71e71e766661e71e76680b19996ccc26,0x599acc6ccccd31ecc7ccccd8ccd0874c86cccd8d8c395c063,0xcca431c19438329a648666661c194382f9999999870878e0be66,0xb34ca2d05f421f087c17ccccc49f78e170f0b87ec3e861bbbde,0x28430acd86a529449385c3c2e1f61f4925dddc49,0x2e5d0cca785c3ff61a94a5142492665426ccab024f1,0x55c442d3ba545449249c2e1e170fba656eee,0x266532185c3ff61a94a512493c49249249,0x49249eeee332b9249b0884cb1feff4221088294a51e,0x27bbbbb95ddc48a6593a4ee92544951,0x254a529ddddc1ddddddddddddddddde588,0x269e3c7665adddd5151eb32ddd9973777557e,0x1bbbbbd088f2b777493ef149975265e4f7911203d,0x7c85d19b3a29144931da2487c888901ea22721,0x665302049ce99d148a4284924ccbe4c0c5330674,0x254873ccc24e7ce7f1512492526624998d391203d,0x143329974ce99d148a2492509249249,0x124924a77219990924cccb0894ccd9f3c225089294a51,0x3c539393949dc4c225333924e7844893f892a,0x92a529400000e00000000000000012c49,0x197a8a1e30894cd073c2247f151499a666a4844a66bcf9e112844bf4227089fe,0xa674ce98e9fbf6782fbf7777407bdef7bbbbbdef60e,0x2cdddddcae249247863c3249246cd86a,0x15294493ef78924924933361248e66d66,0xc22835294a249249254ca699bbfdfe99bc9249,0x18ed63e290fe45f6e92539b8e9996893a73066685294a2c6670,0x6571ff4ce3fe99c9bb98b165294a2492589249,0x12492ddcc6673249333a294a51e2dca6ee,0x9c624a8e37762f5ea953a669c34c49ef77bde,0x7b14cea78f1e6f7b17a676e99def5ebef4cf0deef62,0xf9b17bb1419e69eb4f1e699e59999bf9dfd7626,0x199e99999958a11556244c3ee24e2e99efdec5ec5d066d,0x12789c5d07733332a116c4aeec5ebd32da54e99abde,0x1ef7bdcdec5ef4cf9d33edebd33f4cfedee843717b9a68066,0x599bf9d08b713854c2a492bd32a1995c9997cccc87c7c49,0x1e249249f777a68136682834a683683499a0d25294aee,0x1249266819a120d252b8ccd8ae30694d0a4c1af06915151875e245,0x1262d28cde68679a1c268879a2423b68f8e4409183a48f925a4e1e93fe0d2835e0d78349508bc22ea,0x194eb087d2f5d3e94e8997ac9e991cf4cd860d299ccc1af06915151,0x927bd2a2419f345419bde834a68b14d1906be0835e0d2c1820d212bff08bc22f08bc22ea,0xfffa67699de67c99f7a0d29a360d7835e0d28349508bc22f08bc22eae835fa0d7e845e117e845d4a,0x60d7834958544c29f7893eeef4d0260d284621186669a3a1189a3d4a,0x54a26497ea6930311999493c4924f74d0249,0x2499a4211852b8ab8c23134892b595151af4285,0x17b4f8fae10937d60eeb6fadb7060b82d,0x2b9a4affefd6dffda4d8ce2db6db6db6d,0x1b69349e3c5733a15aca8a8db6ccfd6d,0x6db6db7ebcbe5f7dca52d6a]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_17 : List (List Nat) := maskRows q41W [1,0,2,4,3,5,23] [1173535,5859359,7071,67199,25087,10495,67263,27007,17343,3311,991,4463,4735,1407,1391,1503,17463,29495,34239]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_17 : LevelN true q41T 8 q41d8_17 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x18762246819e0678b4e3399a4e6949a566968ede3e49106461692424989389a500995766589972067fee067d9983fb,0x666699ae1068466119841a69795c60679a62699819e58c819e5ec819da6486832a66d66666841a067841a067,0x5999a69a9a6da69c14d0734640ceb819c534eae69e9a7e10684661198419a67899fda6849a36067,0x6c0cf30b4d2161068466119841a0ca80b266d6846611968466106841b1a0678466106846a067c6249,0x1263b8c3910b0dba499e6e9a830ffd8644665924933309999d4a,0xa944924b12492492492496ee6,0xcd43341ffbfd3514d4666852493348a94a537371e2dca6e,0xf163814a528a892a2451239316a467428f9c5231349222,0x5842109508d8952c6997b4b1e22c05b015151699e6680,0xb0a68c9a926a59a984a846e11b53405cc26846d94a846c4a440ee44,0xa629a9f14d518ba187c4cc356284726a9c5895018727273ba262,0x36f7762ddec5d8bbb8787dc3c34ee4eeec43,0x604b4e7444e926926aa49aad122b1466ce98e8a4400e4,0xf2262ec5dc901ee2ec5dfbb17ee41a226744e44,0x1ee4c43cf8bae244c3c5d3567762e94ff1330d508ee2562,0x7b177777762eeeeec5d8bb1762eeeeeeeee,0xf621c0976db7adb6bd7a15e850b6d,0xdb6db6deb6dbea6fa9eeeeeeee,0xf777775b6db6deb6db6db6dbe,0x69b7a0ebbeb57356dc16e0c16dffdb7ebffee,0x1eeeeee5ad6bc5d066e244c3c5d3577762e9727162666,0x3887357aa11ec4abd8af762eb7bbbbb172fb1762e,0x7bbbbbbbbb10e04beeeeeee7e0e7e08ee63e8910e463,0x1eeee847e0c6831a11f84821218486120ef71ef71eeeeeeeeee,0x7bbbbbbbbbbba0cdef7771ef77760ec1c2e,0xfffba1219ac3bbbbffffeeeeee847e6b1831a0c6847e11f84821218486120eee,0xf77774241063423f0637bbd3237222277bdeeeee6666,0x1eeee577bdef7bdef1f7bdef4d65ef7bdef7bde,0x1f12492341a33332914849249249,0x124b4d66cccca5294cccddbddd98ede17606,0x703333374a9bddd2e777127b1bbba122ec618c63e,0xf13dc3cd1e6b7732b346a6661cae50630e0c69ad1ba6b5e,0x16e5418c3571e2cc492dc78b7774d6cca848a122,0x1537377222277bdef77bbaf5e6666eee,0x7a123eee4e4ef7bde8ee9244446666fe263a7bc7de,0x3eeeee6e6666eeeef7a10df7bdef7bdef79a6b7,0x5999bf9091c247fc6666a897dec5d6deeeef762,0x60cd34f5bddccccdfcec5ddd869893ddef762,0xcd5c78f7737bd8bdef4d70dec5086e269ae59999958a124,0x157628337bbbad3c6a25f7b175ebdddde6,0x599bf9d8bb12261f71e38ba6acf7b17999995092e2,0xabbbd8b17bdef77bdcdef7b17bd35d379bcdec5e,0xe2c5dd2dec1d78af1c5d03c6281e3bdef62eeb8af76266,0x3d8ba126c5092f62c3c5878ba6bb3c66bc9af7def626682df1424b8a125,0x18766248eec38cee3bbc391170e10d66c384970e125c3963ba5eee84366b6668437a125e,0x3092f421b35f33421b086c24b092c24b092c21ad086b0f47fd8ffb1eb330c43,0x2b1ac621ca9d06551d832a6b1832a66d80b878d065424e384a20cac61c492318e33c,0x8c6318f3479ad9a361e68f3472b90c735f8c70650e0ca66832a66d,0xb4d66c38328706533334d80361c250384a1a6b79ae26ba9af9a12884a212884a1a128,0x5a1280700000000000000000000963ccbe07de,0x1f79a6c12cc7f151f7bde69b09999bf4253094fef7bde,0x1f7bde66667777707777777777777777,0xbbcb2069f7bded9b0f77754547def7b66c4dddd,0x155fafbdef7bdef6eeeda4d8cf6db6bd0,0x6bd0f7bde6666b6da4d26e109b49,0xfbdef34d8a598a8a8fbdef7bdef79ab3335,0x155b6fbdef7bdef3569b19b03360c0cd7ff6d,0x7ebfff7bdef7bde6666]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_18 : List (List Nat) := maskRows q41W [4,1,0,3,2,6] [2556319,14815,1663,1331935,3327,17215,12607,7871,959,6783,7935,575,543,24191,3775,14911]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_18 : LevelN true q41T 8 q41d8_18 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x19b1dd026c8740876e24c25233e8ef524474f7a49df7bccccca4,0x38e92a8e109265f1bef7bdef7bdef79a6c969b29b03360,0xe06657fe12a84aa12a84a95ff9544997c49f7bde9acbcd3659662a,0x2547def7bde69b3199994a84aa12a52bdef7bde84abde,0x3e66661449a4a467ecccc24127bdef2931d1b01,0xb6032c9997c8fbdef28a8b4d94cccdef7bccccde,0x7def2a12b84ad5ef7bc749cc4d82493b36193017405c49,0x124cd8a499b2c9638c5449c69b373ffb398770c49c49,0x931df6791233b3493eccca529458cd9d2b9ffa6cfff4da0cccca,0x54a5124cbe64924962495166665294a,0x166533336b37f736133336cd88cd01733332e6d1666,0x2c29b2999ab334d98cccd8cd0963336343bb127e7819f3c68136967,0xcda79e3bfcf224e766928199a0becf05f679b52573819e6d59b5a067965206797d20676666,0x169acda0be819e10682f9999999a0be84b612c82f9999a0be84b612d82f99a12d6,0x2cdbbbba2dd8022008ddd9b5f7766d8dddd9b666dadddd,0xb4db7b8dbb0974db9bbbb8d8dba2ddddddddd8b57763eb,0x1ddddd92c77777612edddddd10b2c8536e88536f0842,0x221425c210879653138e66e1cd9a384b87054cdbf94dc1941539667282a612e84ba0a9,0x1dd16e885a2168b30210b45a2d168b45a2dd,0x7777442108537088421084210b008ee0dd1ff87fe,0xe7ff0f38ffc3ff0842cc0842cc0985981084c2c6166042,0x8b1b3cdc5371e782fa12f84be0becf05f6782fb777745b834eeee0dd,0x3b3726eecdcbbbb3736eeb6e36c261bbb8dbbbbba2d,0x1dddd8b5b77777777777777442cb214dce214dd02,0x44210a13010843cb2ff0ffc3ff0ffc3ff418d94dd3941539667282a6130,0x30634152210b77777744210a6ea9bac4210a6ec9bb44c29bb842,0x1130b1850988842c6dd10b745a2168a008d1663442d,0x4598d10b4598d10b77442108537788421084210e5b5,0x11cc519e66f1e71c262382fb3cde1378e782fa13184c60becf05f6782f85a210b442,0x8842108421084210a34110842108421084210842,0x1140430108850110985379084261630a13210858c21610429bcc42,0x2214ad72b608429bd04214dea210a132108506c8e5b61cc52399c073670e132,0x11c1b337b4def37c4df306cc26509941b306cc26509941b390b21651287fb28b5e342c84b58b2,0x396af30bdcb31949659418d96672ccad6b10a6f358bfd37d7fa0229bea022,0x117f85fe17f85fe96565965ae5f5ff7fb02caf07f8c18dfe831bfd99ff4267fe,0x158850632e6fb5e657995c18ccb9bf20c69bf56d99c65c2699984d178d9984d20c6,0x3995ee4258b2d10858410b098458a0265b0a6fe5884cbc6,0x2284d562163642c85908590a343c96bcb21642c859096b,0x15884b108537f88421084210d6b98a873388e6cf1c26a3ccce00b,0x67015e657995e6613584d7322d9c0a703cc4e09fecc0a705d9c1bfd37d404dfec1fe3fe,0x4ffb00842ff3418d383ffa7088319bfd8d099ce1309b4e15fe84da13384db1b18536e8a6e1,0x114dce29bbc5128ff8516c46882147d82148ca292cc50630a13614267fe808a02210a56b,0x656cff4df4214dfe29c2ffd3860a70dff4e1c28403fd09b0a136ff42012cbcb31fe97da5f7ff418dfe,0xc18dfe84cffd099ffa0c69c3e710831a13384da13684ce0c684da0c684ce7119c4a7139c527159c5a022c12dbc04501160,0xcad72b66127179c627199c6a10084da71b84da10084da1de894a26c8a422d98d163c08f063ed912e44c919a47492d24e3940e100,0x613684da100957255d96de5f897e602299266729ad26d0840213684da1009c7271d9c7a71f840213684da100840213684da1006,0x3ac26d6610842eeeeee108426666108426,0xb099ba02c6669c8199a7216666c66684de7226666c6c66,0x1661084214e16c26666610842eeee6666eee,0x3ccccd05f426f09bc17ccccc29b78429ba042894fba2da8d1851f80a4676,0x64b592d84d2820b7fd9816ce479814270284cd998537a7f85fe9c3184c2,0x11333330bfc2ff4b33d2fd734c95dd35ab7fb0716c0c6133e,0x6133e69c9272569c9a727ff4df9fe9c227289ca613384e213884cc4213427109c34271099c2678dfe,0x309c426709c7fb185a210842d6666666108539508429cac42,0xc05c2c614272210b18421084210bb851a3884213084c2,0x88426661084214e1acc213098421087c3e6ee,0x587c3e69cb272d684e613984e6139684e5a139]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_19 : List (List Nat) := maskRows q41W [4,1,0,2,3,5,35,6] [44703,8863,223,2719,28319,29503,80703,13367,8815,7244575,19071,19007,59775,59711,2687,2671,2911]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_19 : LevelN true q41T 8 q41d8_19 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0x2dacd989cb9999b672f6680b9b03162d8199a730666,0x67316666c6684e999b184210bbbbbb859c59d9a4b76,0x2cc2ce2ceccc29bd7fc2ff4e1cccccc2617f85feeeee,0x16666e6eeee666682fa13a84ea0be6684e999a6dfcf06367ee,0xf77736b661b59a3c2cf226e76692e599a0becf05f676666,0x2cd3993099a6f695d20c69c020c69c71999a0be831a13b82f9998b731e,0x7bb9999b9bbbb99a0356666c66684ee7336666c6,0xe334e68ccccd05f427709dc17ccd09db3365371653786512a7745b71a464b,0xaf2692eb26cb57985ee598cb33966599a6f795d56b9c3e71d69c9272c,0x2d39a8a7369cdd737e2c539c4e7339d4e779984f213ccccb35cbe6ee69cf273de2b,0x1973b8e67a13ce69cd1a73e9cfd9999b32bccae73e80d673f684f1b3399c6,0x2b84f33309eaf1a740d9d07313a1662743d9d1053a2ce8d3a3ce113a40a7499537a74a33a5f1,0x674c9d3674e9d3d99a73e9cfe03684fb1a13f850213f84fe13ec69b826e39ba66f1877e255ee8b723498f0e3f1,0x644e91a1a4bb92f24e46941613e84fe13f84f999a6f895da6fb9c067109c79a7259cb5a13e84fe14084fa59b,0x1e97ef9a64bee9ad9a13ee84ff99a73e9cfda750684fa13f84fe13e684fe13f684fe13e,0x5b59b313a8b3336cea4cccd3a9cea8cccc29d55998b1,0x16e6680d9999b19a141666c6cb3e59fbbbbbb25af2,0x5999b2cf9676669be65775ae0c69c7d999b33063428399eeee6,0x599bbbb99999a7506ccaf32b6666249263c44,0x644f42e5c8172043de92ffdef333329148659c,0x2493ef7bdef7bc7de24924924c1a449,0x49bef7bcd3ab3333294a57bdef7bde3ef789,0x5a7573809c18093ff24a8fffdef7bde57bde66,0xb373a02073fbdee83378f5eef7bdef7bde6,0x166c0d819bbffddd0a177ffb939386834f7bde6,0x599bf898e9d296f7777bdef7bcdccccddddde,0xfbde69d61999bf90a14285fcf7bdef7bde666687862574e4,0x31a5478a922827bdef33337f131d259de97f3bdef79a733666,0xb7f3a759ef7bde69d69999bf901a4eb7fcf7bdef7bde666,0x16b6db1a5fbdef5b6db6dacccd6dbe,0x3ef7adb6ceb96dad39a33337f3beef7afbd675d,0x7def7bdef7bdef7bcd5999adb5ab3335,0x6dbf56666b12c67b9e34c6d6fedb59aaee56d,0xd66930199afd7e6669d59a758669d7a5745ae75f832a59eb60ca6,0xb334d6edf41950a1fcccd81b03099a0356666c666851275a6,0x1666c6c6666665b337cbccadab33337d6143fa143,0x359a143666b6db6d8d3adb6dbef5f62c5e,0x1ea67605ce6ccb665ff3efbf96e2c56db6f4e78bfbe,0x1bd6db6cec36762ab9d8ed5c1a37ebf5ae30ae3,0x42d896625aeb471a7db6dcdbd5772bf5fada3,0xe12fafb8f7a540833c7066f7873b20a7375e05c1a38300c5f7fe145,0x61451c28bf7fc76dbddd33af4d5dc39cf797068f7dd0a28e145ee,0xceb967619d8aae765ab8346fd7ebcbe1f428bdf7cb1aef5,0x33b35b6db7debeeef758347b999b973b3f7ddfc,0x36dbd6db6f771a6dbdddf5eb6d,0x1b7ad5ced16ae146aabf52e4801025dc9,0x4927c7c7087c7893e249c180e02453b49,0x1ff95127fe69896c924db6debd5772aa,0x3544934924f12492492547af5,0x2b9daaae146aaaabdddddddca52956db8bba76b,0xfbde6666fe7d8bf970fd6fadb7d8b17a761b7a73e,0xb7bdef7bdef7ab79bcdec5ec55a76c66666fe5,0xfd6db714edb8a76ef7bdef7b02d9978bec5f5b6d,0x18d42db6db6dacd6db6db6cec56dab,0x339fb32d7f7df7def7ad66b6db6d66b6d,0x36fd56cb6b6db1a8db6db6b5ad76d,0x6edb6dab95d56b5aedb6cc56d33c4d70d6765b6d,0x1b3b57df7df33332d6cccccb5ad6d5ad6666,0x5afd6db6035adf37d71adbf5c6]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_20 : List (List Nat) := maskRows q41W [1,0,2,3,4,5,9,100] [9375,159,44927,40063,41855,35199,20863,7807,7743,33663,8319,8255,28279,2911,40239,59951,96831,68927,69151,23431967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_20 : LevelN true q41T 8 q41d8_20 := levelStep_fast (nl := 1619) (nx := q41x7) (hExpand q41h8 10 11 1024 2048 [0xdb6d8d4adb5ad6b6db6db6db6d,0x36dad8b132e7365ad6bb3b1db6d9da3efbef9ab5,0x1acd6d666666b6d65b2eced95b1362666,0xe05ad6bbf5b7eb6c4b913ed8b7a353b6d6930ab55d,0x72bf5fa59fb662c699ea6b9614e6eb5cede2fa147851fe6b3b632f05,0xb606fafd596c26851dbef9625d40b6f59dc2d,0x2971470559b2b7e9dc6dfe40718acee56bbe29dcf10d2d,0x1b8b772c5f62fae1db326629d0324b6db8bec5677240,0x85b5f0e774c3cd44b73e5967fd8f8ff9121e448f19112078,0x5133a63a4eea9c9eb7deb6a27bc99e77664664,0xff131d130e741ce96a4eef9f1d2d7444e49de124c39312d,0x6a33674c74fe5400c56779c53bd62cd44b71658b3fec7,0x38bf43ca88898a742ce96a4ef79f12250aef7159de70e77c,0x38634b6e5bb97df7df5b7ae1fadf7ae29052d,0x3ef566cafd7f970edb8a4c7b6e57e99370e743c92d,0x6dbf7ddc6a25c506af7762c52a1e26682dff906a62fe62c3,0x38b0f174efbd8872a67762c58a04bc43c506a628352260c3c587327e29d260b7e,0x714efdd3bfc16f8a0d49dce7749dea77cc5d3bef13d06af41abdd3b6f4291feff4290a,0x614985255dd7a7804a9d3c0c991ddd2d0777774d77d0a44e95dde,0x6df77bd7ba5bdf742913c1373377f3a149ee9db7ba7838522149,0x1e24924b97205c8108f1e3f39146469ee9327bba148,0xffbfd0a4294a5124cb424924924f1261489d2c9,0x924924f8934f89f124f41d67c48a784,0x13809c18093ff24a8fffbbba1489e17fdfe85221485294a,0x1eeeeee5777294a57628336f24f0c9d6787eee99f267d,0x7ba612ee666e82de788ee852a789eefe40718b0f161f7138ba78a,0x3dd8bb17fb1416ea852b12bbb177777762ee9e2e0b7c5c3cd,0xe68fb8e21ca99d8ba78aee9dba76b1c0970258e14b852e14b852ea548986355,0x64ca941b162f5be9943dec53c65be83559a0d5fe42970a5ff25a298b6650c535e62,0xcd7b3a641ab3a6c1ab06af4edd3c6f4f1d06ac2970a58dc6037180e262ee1c6ac3cd,0x479bd9a3e18c631e68f3472a6419bdee23b31dfbbd2e541dc3,0x6f78621e01e01887ff852e14b1c2970a5ffc72a470fa62eee99efa6ac,0x7873a741ab3a7f0e0d5e83547c3ee9dae0d5e1cf1f025c09706a8e14b852e14b852fa04b,0x3c3e852fa14b1c0963812fd3c87a75db6d9dfbba78df7bccccdfc,0xfdf7f3def59e47def7bdef7bd3c97bd7def7bdef7be,0x7def5b6d8d5edb5999adb6db5a750666,0x5bf9df7356666b6d6666bb3bbff73bdff77677f953a783,0x19e1678b985a78e9e3e03512f036066666b6fd8d0a6429b0a64299f635898e27f,0x1b17046b15772b6d6931a4cbad283dfafd3c9caecb5cf293cacb4765bc,0xd98be6306994667f9aea6be6fa14c8533e66665ae03565fcbccad9ad,0xb56fa13ebf584f9a14c8531a14cf827960000000000000,0x100000009692def7bde69d45999bf7429dfbdef7a791,0x1f34f2ecccdfafd7def7bdef799999dddde7987,0xbbbbbbbbbbbbbbbcb4b6f7bdef6cea5bbbbfc,0x1e853fbdef7b6799ddddfe5fafbdef7bdef6eee9,0x124925cb902e4085b6fbdef33335,0x14a9ef789269f7bdef78924924951,0x4e109349f7bdef7bde25a79a3809c18093ff,0x124a8fffdef79a79b66665555f7bdef7bde66,0x166afce815d0382f254eb6df7bde66,0xb354a9ef7bb096dbc7def7bdef79b9a7556,0xe066c1819bbffddd0a877ffadb7bdef7bde6e6,0x2ccddddd0a877bdef4f25e69e71999bf97ebef7bde,0x3ef79999ac4ca95235ab6d6666f7bdea9525a8,0xdbcd3aab3337bdef7f3a151e6c0cd81bdef7bf97e,0x1bef7bccccdef7bcdacd67976666d9e6599a79b6,0x1669e7199701b3356666c66f999b1adb6c6b76d,0x1b6dacccd6dab95dd6b5aedb5999befbe,0x7e66666665ad6b66666ad6dbf56666]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8_21 : List (List Nat) := maskRows q41W [4,1,0,3,2,10] [13567,24319,17407,24383,959,20287,2495,2463,17471,20351,11327,12671,20415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l8_21 : LevelN true q41T 8 q41d8_21 := levelStep_fast (nl := 1619) (nx := q41x7) (decHints q41P 1040 [16824868635733259233,10943481139918083601,12096399291985497631,2174661243473501712,1501069964755212305,2163531601653336878,2164873996153744884,9274715280488554721,1233248963983881696,7027453806570406168,8682943279045632353,818323172080972520,1155937362963903707,16742140445337325995,796159730497640560,16220415494334405595,16213428253366058480,1517171736193145520,3310956117962567948,9765458769512489262,15483170558216101918,12891679174830448819,16606476626958868608,7306824749078898288,2117085522075641356,15424971110903547921,7532004713645041169,13093205937667571726,7523377942824177072,13095817563040931944,16102188803877728608,7388268883054390867,15191458542661363559,897639594925716850,9630912072240273143,9545280857767828984,7923091157604855288,9763741902818440269,9761455295841085407,17934879599733731695,1654994228779432317,7966678483863056751,16106703016759385985,8784370570270501287,4505768393868364616,9262417931016243231,902279753964094830,7500778693225591016,578900699728318696,9587754209844234936,4463883120135354380,17896849619936634886,9075009050390337117,15483173856751184074,10207372402677283653,12747574047725313806,7340700714034495111,12325941757277003257,9779579226511015416,16096008964225758843,5617792510299337698,16103578926397126237,17453383183635445845,16112030029501641581,17460982951502020534,10943623227107910941,17460982951943109508,1981004286418167069,1040586787416798839,4286854377605199868,16083794592809832679,17827347444084405431,8536125070215882301,5245143189665248886,8884674950153383304,17882817236545514872,2159397387044936061,3908552075368934453,7531822352986109205,6176650666650853861,15744013133030012895,6319724838637045831,5819184058761958773,873231824992935413,2186630053960475916,7196521727558924411,1218250458550666884,16093024387555929704,9851588472428427926,6349602580334108462,12359318309479572872,6320106285959918856,8169750154899933307,17359031846123804190,16100587533022641021,4465151312267212113,6230000586008852054,9547252838574225014,17605900725215522296,8468324406961394973,6375838909233387640,9076535649763676639,16072887164434769355,13079965936093388471,8885815256963502170,6811241296651403493,6190332369272988133,16509780094107941662,8138950017]) q41cfg q41l7 q41n7 rfl (by decide +kernel)
def q41d8 := ((((q41d8_0 ++ q41d8_1) ++ (q41d8_2 ++ (q41d8_3 ++ q41d8_4))) ++ ((q41d8_5 ++ (q41d8_6 ++ q41d8_7)) ++ (q41d8_8 ++ (q41d8_9 ++ q41d8_10)))) ++ (((q41d8_11 ++ q41d8_12) ++ (q41d8_13 ++ (q41d8_14 ++ q41d8_15))) ++ ((q41d8_16 ++ (q41d8_17 ++ q41d8_18)) ++ (q41d8_19 ++ (q41d8_20 ++ q41d8_21)))))
theorem q41l8 : LevelN true q41T 8 q41d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append q41l8_0 q41l8_1) (LevelN_append q41l8_2 (LevelN_append q41l8_3 q41l8_4))) (LevelN_append (LevelN_append q41l8_5 (LevelN_append q41l8_6 q41l8_7)) (LevelN_append q41l8_8 (LevelN_append q41l8_9 q41l8_10)))) (LevelN_append (LevelN_append (LevelN_append q41l8_11 q41l8_12) (LevelN_append q41l8_13 (LevelN_append q41l8_14 q41l8_15))) (LevelN_append (LevelN_append q41l8_16 (LevelN_append q41l8_17 q41l8_18)) (LevelN_append q41l8_19 (LevelN_append q41l8_20 q41l8_21)))))
def q41x8 := toC16 q41d8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41n8 : 385 = q41d8.length := by
  simp only [q41d8,List.length_append,q41d8_0,q41d8_1,q41d8_2,q41d8_3,q41d8_4,q41d8_5,q41d8_6,q41d8_7,q41d8_8,q41d8_9,q41d8_10,q41d8_11,q41d8_12,q41d8_13,q41d8_14,q41d8_15,q41d8_16,q41d8_17,q41d8_18,q41d8_19,q41d8_20,q41d8_21,wireMaskSize,wireBankSize] <;> rfl
def q41h9 : Array Nat := #[12687,29207,667,41631,197536,205729,62243,144292,74661,230310,140199,21039,16831,4194655,8687,45937,132082,152563,4981,25590,58359,119547,127996,33789,50047]
def q41d9_0 : List (List Nat) := maskRows q41W [1,0,3,5,2,4] [831,799,7615,11007,639,607,1343,4031,2431,3263,12351,1151,6079,4607,895,4415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l9_0 : LevelN true q41T 9 q41d9_0 := levelStep_fast (nl := 385) (nx := q41x8) (hExpand q41h9 7 10 128 1024 [0x3b6d86da5b76d2ddb6d2df2e1b6ce5c76c6,0xe365dd6dda5cb6dbaeb6973db6974975db4bb6,0x76977db4bc6da5e76cbb65db76db7697a22,0x65ee5f25f65fa5fd66015557b76edda604a6089660d5557b17625,0xaaaf6eddbb2aaacba4bafdd309a6174c34c3e988989cb9776,0x3315bb7698b98c98d98e98f99099199280999355809809eddbb7699499599699780999855,0x3013013dbb76ed012ab013dbb76ed012b012bb4b9ec0003ee,0x461861861861b69993ccd1f83fe780d99b55,0xc069fb9d13899c004ce80180267800203667c180,0x98c00e8010203ae2682687880d9a25580d80def021021df85580d,0x1e20438efdd603576d013b0db4d1eda6936d34bb6,0x5edb18d8db2cd36eb408edbadb6da69f6,0x3b6db6db6db4d41c8ff9ff3acd4aaaaa27,0xa27fca6a8966ad55551281125555fe047f4555540,0x11b6004d60026b40135c006003030fa3a,0x109401d6d2e92ea06d34fa6bc0d360069b1034d90,0x237d037d03250325026ce6d26d66db89b79b8e3ecdcaafd,0x3f7ba54bdf89ba9bbe3ecde2afdfbdd2a5efc2afde12f1dfbafd,0xacba4bac0489bd137c26fc4e00fa3e84a12ce0ce14e1ce24e2ce34e3ce47d9c9,0xfdfbf7ea54a952ce54e5ce64e6fd9cefbf7efd4a952a5fbf7efd4a952a5,0xfdfbf7eedb6d39fb69d0d86da7476cf6c6,0x71b2eeb68139d2db6ebadb6d35fb4e9edb6,0xe9d4db6db6d027b69d5229d69d79d89d99da59db5555813,0xc09c09c09cee14ee92cef2aaac09940992aaac09c09c09c09aaaae,0x65d860369d3d80006186814180c309df,0x914f009e100013c5c4f1cf2710293caab029029de056057bedb82,0x6798a05279d56050bb940a906009e80008149e90600c6,0x401d00205475c2ac0a7102bc77eeb028bb6db4f56,0x769ebd86db4f64f6edb39eedb631b1b659ef,0xeeb40b6dbadb6d361b6db4f86db6db6,0x15db69f1229f29f39f49f59f659f755558168168168169f829f9259fa5,0xaaac0b140b12aaac0b40b40b40b2aaa800013f6009fc,0x1db0027f400c00606102e3a103000eb4bb8,0x380d80da7c301a7f861860340c09ff22a00,0x3c500d017102f406ab02f02fde062063bf05408502f40aab02e5dca060b85,0x5605f8818e3bf758175db6da81b6d40fb6a08db504e,0xe1b636365dd6819db75b6da6c76db6,0xbdb6db6db6a0a22fdb6d682d5556067f819,0x1fdb6d68315556064a0649b6db6d55574bc0,0x380d3a8301b3d8000681a180c30a0d,0x341d41f420e84684a84dd0a0a15000142d03542eab035035de06e06fbba18a19,0x3435436c50e0000a1d81aa1e5581a81aef037037df6cd5c0d381b,0x5f710340c0c00e8010363aeeb034bb6db50fe,0x3b5106da8876d445b0db1b1b2eeb40e6dba,0x76db4d96db69fedb6d9edb65db6a23,0x122a24744b44cd689d5556072072072071951435a29555581c281c,0x49ab57038e07155540000a2a005158028b00,0x1145bb6000318180f5170e840f003ad2f230,0x8c30d80d9e18618517ff461fb7462db,0xfa8c957deeffc0f776dba337ea3455f7bbc0f40f776db,0x5b6fcbe5a35d46c28df51c097a98b9999a89b39c19d59df9f19ffa0aa0da23a2f,0x3f3e7cf9cb972e54734750434774789e8f5d1f51fd20520d213f9487f2913e1be7c,0x131be7ce5d72e5cb972ea91691a91e8e68ea8ee8f292292692a92fe5267cf9f3e72,0xf2e5cb972a4da4ea4fa50f94a3f3e7cf9cb972e5f3e7cf9cb972e5f3e7c,0x1f8531873cda4e1111116a52a53383e214a94aa541c5f9242,0xc1217324691691a91ca958f4ae74f4aff9ff3c1352c1d24131d13a272,0x1821a56fca9649252d124826244b997f4b6e970f4bbfd2f52fd301da4a61,0x609a988e64904c631e0991e8f04e8c139fafd27f04dfc13fe8a2920991]) q41cfg q41l8 q41n8 rfl (by decide +kernel)
def q41d9_1 : List (List Nat) := maskRows q41W [4,1,0,3,2,5] [1919,1215,1791,1087,1599,1663,479,2239,2367,703,7103,735]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l9_1 : LevelN true q41T 9 q41d9_1 := levelStep_fast (nl := 385) (nx := q41x8) (hExpand q41h9 7 10 128 1024 [0x962040b51cd1d7c2a56826274c74c854cb4ccca085241098c46,0x1494cf0434d05d738282828e7d14c6ccd14dace19111150795181242824,0x25ccb9d1cd1d152b534d35535d36536d37537c10d382449043043ce0a20a39d389539124,0x34e6492084b9973282148920879c1441473e69208521f53a53a8a7638a77,0x1a78d4f27a57826a3ba3cf877fd3d1e9eff674e9d398c7327a7c4f4fa7,0xf48d3f414d3f9e0a51829eba97b98e39e6da71275a7827ca803fa10a24fd3a74e9d1,0x60a60a51a3ba3c3d2bd34d35535fe7fce9ea00e9d39d13c14a30527fea06a0bf,0x29ea0d3a74e9d182982947f4ffa7fe0a7f4514e9d1798798,0x197c98fe3fe271675f89f3e1b6fdef7a0ab882be1b82c6dd423,0x16ea15b6db3333f3e9b82da866dbebaa48fe9b3f,0xba876db7ea88f7bde82afe0b7f6dba897ea8af7bde82a,0x182d82d82a6db6dbf7bde97d99039e6de71a76278e7d2805d08d09512b,0x68c6a2f5465469c1f5470a8fa9082ef7a0b9182f82f46924f4da7750effa91,0x2db6e0baa48fe82e3a2744eea4ea51d4ad4b1e974f4f752f53105d533e,0x1f4174172305f05e8ff059522fcfce0be0bdc17a305d53505d536737a0b8c6,0x4f05c8f4782f460bcfd23e82ef54e6fc54e8ff36ea7a907fa9faa0,0x6997faa1fea460ba0b20b3c6f1bf82c41d7e81020ffa97e991fff9b89c79d99e4,0x19f5a02742744ce0b3de82c4081020a4afe9bbf6ffa917544e0b2a8fde82c,0x1fd07e83f754954b54d54ee0b2aa3de82c82c40810207e7e681a082c,0x1f41679e6c554b0deaaa6e0b9b7556dbaac6db,0x16d98cccdfaab5f4e0c5b7d4bfcc91cfc4e44ed713edc3,0xba146dfbdef23c415f14967a6f3b6dbaa27eaae3fbc7,0x144e89db6fd55fef7bc8c18c18a2db6dc18b6fde,0xfbd5615635655673013273373533733933b73cb3ef40741742f44f464860ce0cd098c6ab4a44ab5,0xd5b55bd5c55cd5d55dd5e21833833434994b14e150151152554755c860ce0cd0d5ed5f55fd6021833833,0xa143067066866066538ff89ca7987989dce27e386e861b7e,0x1f7bd055c415f0dbac17584dd26ff4e3fb6dd523f55efbde,0xfa0abf834fdb8356db6ccccfcfa6e0d2b0db6fa,0x7a7588db6fd58bef7bd055069069054db6dc1a36fde,0x3ef14cacd014dd4e591113a192658816205ef412173,0x12e749c45502ea4ea95d63563952e9532d64564c1b55f7bd06d06dce0de0df9bac4,0x2eb2ab2db6da4accf7a0d8b99732aca835acb7e7e706ef9a4,0x359b06d59de37a0d8c62836e7d141bf38372eb9fa0dbd59fab405688ad2,0x1d5a74835a95ab5ad4f75af5b0dbacaacb836835835f1bc68358354dd264c99326,0x3d4c14cb4d0cd54ddce64eecf34fcd023a1aa1ba28746706bef41aa64c993527d2cd395413,0x351352954d54ee0d6affde8358354c993266eb2ab2dd6cb835adaf7a0d60d5326,0x53267e7e699334c9a0d7d06be79b15b6c37ab71b,0x5d6eb6eb79b8366db6d98cccdfab7df4e0e5b,0x2fa2997e0b89cd22226dbf7bde2e0b8a5022fdb,0x16fd581ef7bd055fc1cfedb6eb65fab83def7a0a8b993,0x16db6dfbdef4c1ccc4d14d5cde4e7570d71571d724ef4f3cfd502d0650f514d1a21,0xc1d41d21ae5a44ae6ae7ae8ae9a51a5aa73a83a8aa99aa8aaf4307507484c63575575d76576a183a,0xc1d21ac5accadaae043075074850c1d41d21]) q41cfg q41l8 q41n8 rfl (by decide +kernel)
def q41d9 := (q41d9_0 ++ q41d9_1)
theorem q41l9 : LevelN true q41T 9 q41d9 := (LevelN_append q41l9_0 q41l9_1)
def q41x9 := toC16 q41d9
theorem q41n9 : 28 = q41d9.length := rfl
def q41h10 : Array Nat := #[262167,186952,187465,571,47]
def q41d10 : List (List Nat) := [[w4,w0,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q41l10 : LevelN true q41T 10 q41d10 := levelStep_fast (nl := 28) (nx := q41x9) (hExpand q41h10 4 9 16 512 [0x1895bd705c5725cd745d5765dd785e57affb6d5ed7c5f57e5fd8060582,0x760ffedb5846158661f623fedb7fed,0x6dff]) q41cfg q41l9 q41n9 rfl (by decide +kernel)
theorem q41L : LowN true q41R q41T 11 := lowSearch q41B q41l10 (by decide +kernel)

def T_raw : Nat := 12718218127268590343
def wit : Circuit := ⟨[⟨.not, [2]⟩,⟨.and, [2,0]⟩,⟨.or, [3,0]⟩,⟨.and, [8,1]⟩,⟨.and, [4,7]⟩,⟨.and, [4,1]⟩,⟨.or, [11,6]⟩,⟨.or, [3,12]⟩,⟨.and, [5,12]⟩,⟨.or, [14,9]⟩,⟨.not, [15]⟩,⟨.or, [10,16]⟩,⟨.and, [13,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := T_raw) (Tp := q41T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 14) (by decide +kernel) (by decide +kernel) q41B (by change LowN true q41R q41T 11; exact q41L) h hlt
end PEqualNP.Outside.V_meta_127678__k13

theorem PEqualNP.Outside.V_meta_127678__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12718218127268590343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12718218127268590343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127678__k13.upper, PEqualNP.Outside.V_meta_127678__k13.lower⟩
