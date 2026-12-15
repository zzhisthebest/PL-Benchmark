Require Export Metalib.Metatheory.
(** syntax *)
Definition tmvar := var. (*r variables *)
Definition covar := var. (*r coercion variables *)
Definition datacon := atom.
Definition const := atom.
Definition tyfam := atom.
Inductive relflag : Set :=  (*r relevance flag *)
 | Rel : relflag
 | Irrel : relflag.

Inductive tm : Set :=  (*r types and kinds *)
 | a_Star : tm
 | a_Dangling (_:nat) (* an unbound exterior slot, never a locally bound name *)
 | a_Var_f (x:tmvar)
 | a_Abs (rho:relflag) (A:tm) (binder:atom) (b:tm)
 | a_UAbs (rho:relflag) (binder:atom) (b:tm)
 | a_App (a:tm) (rho:relflag) (b:tm)
 | a_Fam (F:tyfam)
 | a_Const (T:const)
 | a_Pi (rho:relflag) (A:tm) (binder:atom) (B:tm)
 | a_Conv (a:tm) (g:co)
 | a_CPi (phi:constraint) (B:tm)
 | a_CAbs (phi:constraint) (b:tm)
 | a_UCAbs (b:tm)
 | a_CApp (a:tm) (g:co)
 | a_Bullet : tm
 | a_DataCon (K:datacon)
 | a_Case (a:tm) (brs5:brs)
with brs : Set :=  (*r case branches *)
 | br_None : brs
 | br_One (K:datacon) (a:tm) (brs5:brs)
with co : Set :=  (*r explicit coercions *)
 | g_Triv : co
 | g_Var_b (_:nat)
 | g_Var_f (c:covar)
 | g_Beta (a:tm) (b:tm)
 | g_Refl (a:tm)
 | g_Refl2 (a:tm) (b:tm) (g:co)
 | g_Sym (g:co)
 | g_Trans (g1:co) (g2:co)
 | g_PiCong (rho:relflag) (g1:co) (binder:atom) (g2:co)
 | g_AbsCong (rho:relflag) (g1:co) (binder:atom) (g2:co)
 | g_AppCong (g1:co) (rho:relflag) (g2:co)
 | g_PiFst (g:co)
 | g_CPiFst (g:co)
 | g_IsoSnd (g:co)
 | g_PiSnd (g1:co) (g2:co)
 | g_CPiCong (g1:co) (g3:co)
 | g_CAbsCong (g1:co) (g3:co) (g4:co)
 | g_CAppCong (g:co) (g1:co) (g2:co)
 | g_CPiSnd (g:co) (g1:co) (g2:co)
 | g_Cast (g1:co) (g2:co)
 | g_EqCong (g1:co) (A:tm) (g2:co)
 | g_IsoConv (phi1:constraint) (phi2:constraint) (g:co)
 | g_Eta (a:tm)
 | g_Left (g:co) (g':co)
 | g_Right (g:co) (g':co)
with constraint : Set :=  (*r props *)
 | Eq (a:tm) (b:tm) (A:tm).

Fixpoint names_tm  (e:tm) {struct e} : atoms := match e with
 | a_Star => empty
 | a_Dangling p0 => empty
 | a_Var_f p0 => singleton p0
 | a_Abs p0 p1 binder p2 => add binder (union (union empty (names_tm p1)) (names_tm p2))
 | a_UAbs p0 binder p1 => add binder (union empty (names_tm p1))
 | a_App p0 p1 p2 => (union (union empty (names_tm p0)) (names_tm p2))
 | a_Fam p0 => empty
 | a_Const p0 => empty
 | a_Pi p0 p1 binder p2 => add binder (union (union empty (names_tm p1)) (names_tm p2))
 | a_Conv p0 p1 => (union (union empty (names_tm p0)) (names_co p1))
 | a_CPi p0 p1 => (union (union empty (names_constraint p0)) (names_tm p1))
 | a_CAbs p0 p1 => (union (union empty (names_constraint p0)) (names_tm p1))
 | a_UCAbs p0 => (union empty (names_tm p0))
 | a_CApp p0 p1 => (union (union empty (names_tm p0)) (names_co p1))
 | a_Bullet => empty
 | a_DataCon p0 => empty
 | a_Case p0 p1 => (union (union empty (names_tm p0)) (names_brs p1))
 end
with names_brs  (e:brs) {struct e} : atoms := match e with
 | br_None => empty
 | br_One p0 p1 p2 => (union (union empty (names_tm p1)) (names_brs p2))
 end
with names_co  (e:co) {struct e} : atoms := match e with
 | g_Triv => empty
 | g_Var_b p0 => empty
 | g_Var_f p0 => empty
 | g_Beta p0 p1 => (union (union empty (names_tm p0)) (names_tm p1))
 | g_Refl p0 => (union empty (names_tm p0))
 | g_Refl2 p0 p1 p2 => (union (union (union empty (names_tm p0)) (names_tm p1)) (names_co p2))
 | g_Sym p0 => (union empty (names_co p0))
 | g_Trans p0 p1 => (union (union empty (names_co p0)) (names_co p1))
 | g_PiCong p0 p1 binder p2 => add binder (union (union empty (names_co p1)) (names_co p2))
 | g_AbsCong p0 p1 binder p2 => add binder (union (union empty (names_co p1)) (names_co p2))
 | g_AppCong p0 p1 p2 => (union (union empty (names_co p0)) (names_co p2))
 | g_PiFst p0 => (union empty (names_co p0))
 | g_CPiFst p0 => (union empty (names_co p0))
 | g_IsoSnd p0 => (union empty (names_co p0))
 | g_PiSnd p0 p1 => (union (union empty (names_co p0)) (names_co p1))
 | g_CPiCong p0 p1 => (union (union empty (names_co p0)) (names_co p1))
 | g_CAbsCong p0 p1 p2 => (union (union (union empty (names_co p0)) (names_co p1)) (names_co p2))
 | g_CAppCong p0 p1 p2 => (union (union (union empty (names_co p0)) (names_co p1)) (names_co p2))
 | g_CPiSnd p0 p1 p2 => (union (union (union empty (names_co p0)) (names_co p1)) (names_co p2))
 | g_Cast p0 p1 => (union (union empty (names_co p0)) (names_co p1))
 | g_EqCong p0 p1 p2 => (union (union (union empty (names_co p0)) (names_tm p1)) (names_co p2))
 | g_IsoConv p0 p1 p2 => (union (union (union empty (names_constraint p0)) (names_constraint p1)) (names_co p2))
 | g_Eta p0 => (union empty (names_tm p0))
 | g_Left p0 p1 => (union (union empty (names_co p0)) (names_co p1))
 | g_Right p0 p1 => (union (union empty (names_co p0)) (names_co p1))
 end
with names_constraint  (e:constraint) {struct e} : atoms := match e with
 | Eq p0 p1 p2 => (union (union (union empty (names_tm p0)) (names_tm p1)) (names_tm p2))
 end.
Fixpoint at_site_tm (site:list atom) (e:tm) {struct e} : tm := match e with
 | a_Star => a_Star
 | a_Dangling p0 => match nth_error site p0 with Some z=>a_Var_f z | None=>a_Dangling (p0-length site) end
 | a_Var_f p0 => a_Var_f p0
 | a_Abs p0 p1 binder p2 => a_Abs p0 (at_site_tm site p1) binder (at_site_tm site p2)
 | a_UAbs p0 binder p1 => a_UAbs p0 binder (at_site_tm site p1)
 | a_App p0 p1 p2 => a_App (at_site_tm site p0) p1 (at_site_tm site p2)
 | a_Fam p0 => a_Fam p0
 | a_Const p0 => a_Const p0
 | a_Pi p0 p1 binder p2 => a_Pi p0 (at_site_tm site p1) binder (at_site_tm site p2)
 | a_Conv p0 p1 => a_Conv (at_site_tm site p0) (at_site_co site p1)
 | a_CPi p0 p1 => a_CPi (at_site_constraint site p0) (at_site_tm site p1)
 | a_CAbs p0 p1 => a_CAbs (at_site_constraint site p0) (at_site_tm site p1)
 | a_UCAbs p0 => a_UCAbs (at_site_tm site p0)
 | a_CApp p0 p1 => a_CApp (at_site_tm site p0) (at_site_co site p1)
 | a_Bullet => a_Bullet
 | a_DataCon p0 => a_DataCon p0
 | a_Case p0 p1 => a_Case (at_site_tm site p0) (at_site_brs site p1)
 end
with at_site_brs (site:list atom) (e:brs) {struct e} : brs := match e with
 | br_None => br_None
 | br_One p0 p1 p2 => br_One p0 (at_site_tm site p1) (at_site_brs site p2)
 end
with at_site_co (site:list atom) (e:co) {struct e} : co := match e with
 | g_Triv => g_Triv
 | g_Var_b p0 => g_Var_b p0
 | g_Var_f p0 => g_Var_f p0
 | g_Beta p0 p1 => g_Beta (at_site_tm site p0) (at_site_tm site p1)
 | g_Refl p0 => g_Refl (at_site_tm site p0)
 | g_Refl2 p0 p1 p2 => g_Refl2 (at_site_tm site p0) (at_site_tm site p1) (at_site_co site p2)
 | g_Sym p0 => g_Sym (at_site_co site p0)
 | g_Trans p0 p1 => g_Trans (at_site_co site p0) (at_site_co site p1)
 | g_PiCong p0 p1 binder p2 => g_PiCong p0 (at_site_co site p1) binder (at_site_co site p2)
 | g_AbsCong p0 p1 binder p2 => g_AbsCong p0 (at_site_co site p1) binder (at_site_co site p2)
 | g_AppCong p0 p1 p2 => g_AppCong (at_site_co site p0) p1 (at_site_co site p2)
 | g_PiFst p0 => g_PiFst (at_site_co site p0)
 | g_CPiFst p0 => g_CPiFst (at_site_co site p0)
 | g_IsoSnd p0 => g_IsoSnd (at_site_co site p0)
 | g_PiSnd p0 p1 => g_PiSnd (at_site_co site p0) (at_site_co site p1)
 | g_CPiCong p0 p1 => g_CPiCong (at_site_co site p0) (at_site_co site p1)
 | g_CAbsCong p0 p1 p2 => g_CAbsCong (at_site_co site p0) (at_site_co site p1) (at_site_co site p2)
 | g_CAppCong p0 p1 p2 => g_CAppCong (at_site_co site p0) (at_site_co site p1) (at_site_co site p2)
 | g_CPiSnd p0 p1 p2 => g_CPiSnd (at_site_co site p0) (at_site_co site p1) (at_site_co site p2)
 | g_Cast p0 p1 => g_Cast (at_site_co site p0) (at_site_co site p1)
 | g_EqCong p0 p1 p2 => g_EqCong (at_site_co site p0) (at_site_tm site p1) (at_site_co site p2)
 | g_IsoConv p0 p1 p2 => g_IsoConv (at_site_constraint site p0) (at_site_constraint site p1) (at_site_co site p2)
 | g_Eta p0 => g_Eta (at_site_tm site p0)
 | g_Left p0 p1 => g_Left (at_site_co site p0) (at_site_co site p1)
 | g_Right p0 p1 => g_Right (at_site_co site p0) (at_site_co site p1)
 end
with at_site_constraint (site:list atom) (e:constraint) {struct e} : constraint := match e with
 | Eq p0 p1 p2 => Eq (at_site_tm site p0) (at_site_tm site p1) (at_site_tm site p2)
 end.
Definition exchange x y (z:atom) := if Atom.eq_dec x z then y else if Atom.eq_dec y z then x else z.
Fixpoint walk_tm (avoid:atoms) (rename:atom->atom) (site:list atom) (co_depth:nat)
 (free:atom -> list atom -> tm) (co_slot:nat -> list atom -> nat -> co) (e:tm) {struct e} : tm := match e with
 | a_Star => a_Star
 | a_Dangling p0 => a_Dangling p0
 | a_Var_f p0 => free (rename p0) site
 | a_Abs p0 p1 binder p2 => let fresh:=proj1_sig (atom_fresh avoid) in a_Abs p0 (walk_tm avoid rename site co_depth free co_slot p1) fresh (walk_tm (add fresh avoid) (fun a=>exchange (rename binder) fresh (rename a)) (fresh::site) co_depth free co_slot p2)
 | a_UAbs p0 binder p1 => let fresh:=proj1_sig (atom_fresh avoid) in a_UAbs p0 fresh (walk_tm (add fresh avoid) (fun a=>exchange (rename binder) fresh (rename a)) (fresh::site) co_depth free co_slot p1)
 | a_App p0 p1 p2 => a_App (walk_tm avoid rename site co_depth free co_slot p0) p1 (walk_tm avoid rename site co_depth free co_slot p2)
 | a_Fam p0 => a_Fam p0
 | a_Const p0 => a_Const p0
 | a_Pi p0 p1 binder p2 => let fresh:=proj1_sig (atom_fresh avoid) in a_Pi p0 (walk_tm avoid rename site co_depth free co_slot p1) fresh (walk_tm (add fresh avoid) (fun a=>exchange (rename binder) fresh (rename a)) (fresh::site) co_depth free co_slot p2)
 | a_Conv p0 p1 => a_Conv (walk_tm avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 | a_CPi p0 p1 => a_CPi (walk_constraint avoid rename site co_depth free co_slot p0) (walk_tm avoid rename site (S co_depth) free co_slot p1)
 | a_CAbs p0 p1 => a_CAbs (walk_constraint avoid rename site co_depth free co_slot p0) (walk_tm avoid rename site (S co_depth) free co_slot p1)
 | a_UCAbs p0 => a_UCAbs (walk_tm avoid rename site (S co_depth) free co_slot p0)
 | a_CApp p0 p1 => a_CApp (walk_tm avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 | a_Bullet => a_Bullet
 | a_DataCon p0 => a_DataCon p0
 | a_Case p0 p1 => a_Case (walk_tm avoid rename site co_depth free co_slot p0) (walk_brs avoid rename site co_depth free co_slot p1)
 end
with walk_brs (avoid:atoms) (rename:atom->atom) (site:list atom) (co_depth:nat)
 (free:atom -> list atom -> tm) (co_slot:nat -> list atom -> nat -> co) (e:brs) {struct e} : brs := match e with
 | br_None => br_None
 | br_One p0 p1 p2 => br_One p0 (walk_tm avoid rename site co_depth free co_slot p1) (walk_brs avoid rename site co_depth free co_slot p2)
 end
with walk_co (avoid:atoms) (rename:atom->atom) (site:list atom) (co_depth:nat)
 (free:atom -> list atom -> tm) (co_slot:nat -> list atom -> nat -> co) (e:co) {struct e} : co := match e with
 | g_Triv => g_Triv
 | g_Var_b p0 => co_slot p0 site co_depth
 | g_Var_f p0 => g_Var_f p0
 | g_Beta p0 p1 => g_Beta (walk_tm avoid rename site co_depth free co_slot p0) (walk_tm avoid rename site co_depth free co_slot p1)
 | g_Refl p0 => g_Refl (walk_tm avoid rename site co_depth free co_slot p0)
 | g_Refl2 p0 p1 p2 => g_Refl2 (walk_tm avoid rename site co_depth free co_slot p0) (walk_tm avoid rename site co_depth free co_slot p1) (walk_co avoid rename site co_depth free co_slot p2)
 | g_Sym p0 => g_Sym (walk_co avoid rename site co_depth free co_slot p0)
 | g_Trans p0 p1 => g_Trans (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 | g_PiCong p0 p1 binder p2 => let fresh:=proj1_sig (atom_fresh avoid) in g_PiCong p0 (walk_co avoid rename site co_depth free co_slot p1) fresh (walk_co (add fresh avoid) (fun a=>exchange (rename binder) fresh (rename a)) (fresh::site) co_depth free co_slot p2)
 | g_AbsCong p0 p1 binder p2 => let fresh:=proj1_sig (atom_fresh avoid) in g_AbsCong p0 (walk_co avoid rename site co_depth free co_slot p1) fresh (walk_co (add fresh avoid) (fun a=>exchange (rename binder) fresh (rename a)) (fresh::site) co_depth free co_slot p2)
 | g_AppCong p0 p1 p2 => g_AppCong (walk_co avoid rename site co_depth free co_slot p0) p1 (walk_co avoid rename site co_depth free co_slot p2)
 | g_PiFst p0 => g_PiFst (walk_co avoid rename site co_depth free co_slot p0)
 | g_CPiFst p0 => g_CPiFst (walk_co avoid rename site co_depth free co_slot p0)
 | g_IsoSnd p0 => g_IsoSnd (walk_co avoid rename site co_depth free co_slot p0)
 | g_PiSnd p0 p1 => g_PiSnd (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 | g_CPiCong p0 p1 => g_CPiCong (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site (S co_depth) free co_slot p1)
 | g_CAbsCong p0 p1 p2 => g_CAbsCong (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site (S co_depth) free co_slot p1) (walk_co avoid rename site co_depth free co_slot p2)
 | g_CAppCong p0 p1 p2 => g_CAppCong (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1) (walk_co avoid rename site co_depth free co_slot p2)
 | g_CPiSnd p0 p1 p2 => g_CPiSnd (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1) (walk_co avoid rename site co_depth free co_slot p2)
 | g_Cast p0 p1 => g_Cast (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 | g_EqCong p0 p1 p2 => g_EqCong (walk_co avoid rename site co_depth free co_slot p0) (walk_tm avoid rename site co_depth free co_slot p1) (walk_co avoid rename site co_depth free co_slot p2)
 | g_IsoConv p0 p1 p2 => g_IsoConv (walk_constraint avoid rename site co_depth free co_slot p0) (walk_constraint avoid rename site co_depth free co_slot p1) (walk_co avoid rename site co_depth free co_slot p2)
 | g_Eta p0 => g_Eta (walk_tm avoid rename site co_depth free co_slot p0)
 | g_Left p0 p1 => g_Left (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 | g_Right p0 p1 => g_Right (walk_co avoid rename site co_depth free co_slot p0) (walk_co avoid rename site co_depth free co_slot p1)
 end
with walk_constraint (avoid:atoms) (rename:atom->atom) (site:list atom) (co_depth:nat)
 (free:atom -> list atom -> tm) (co_slot:nat -> list atom -> nat -> co) (e:constraint) {struct e} : constraint := match e with
 | Eq p0 p1 p2 => Eq (walk_tm avoid rename site co_depth free co_slot p0) (walk_tm avoid rename site co_depth free co_slot p1) (walk_tm avoid rename site co_depth free co_slot p2)
 end.
Definition untouched_co (i:nat) (_:list atom) (_:nat) := g_Var_b i.
Definition untouched_tm (a:atom) (_:list atom) := a_Var_f a.
Definition instantiate_tm (binder:atom) (body:tm) (arg:tm) :=
 walk_tm (add binder (union (names_tm body) (names_tm arg))) (fun a=>a) nil 0
   (fun x site=>if Atom.eq_dec x binder then at_site_tm site arg else a_Var_f x) untouched_co body.
Definition open_tm_wrt_co (body:tm) (arg:co) :=
 walk_tm (union (names_tm body) (names_co arg)) (fun a=>a) nil 0 untouched_tm
   (fun i site k=>match Nat.compare i k with Lt=>g_Var_b i | Datatypes.Eq=>at_site_co site arg | Gt=>g_Var_b (Nat.pred i) end) body.
Definition alpha_tm (p q:tm) :=
 let avoid := union (names_tm p) (names_tm q) in
 walk_tm avoid (fun a=>a) nil 0 untouched_tm untouched_co p =
 walk_tm avoid (fun a=>a) nil 0 untouched_tm untouched_co q.
Definition instantiate_brs (binder:atom) (body:brs) (arg:tm) :=
 walk_brs (add binder (union (names_brs body) (names_tm arg))) (fun a=>a) nil 0
   (fun x site=>if Atom.eq_dec x binder then at_site_tm site arg else a_Var_f x) untouched_co body.
Definition open_brs_wrt_co (body:brs) (arg:co) :=
 walk_brs (union (names_brs body) (names_co arg)) (fun a=>a) nil 0 untouched_tm
   (fun i site k=>match Nat.compare i k with Lt=>g_Var_b i | Datatypes.Eq=>at_site_co site arg | Gt=>g_Var_b (Nat.pred i) end) body.
Definition alpha_brs (p q:brs) :=
 let avoid := union (names_brs p) (names_brs q) in
 walk_brs avoid (fun a=>a) nil 0 untouched_tm untouched_co p =
 walk_brs avoid (fun a=>a) nil 0 untouched_tm untouched_co q.
Definition instantiate_co (binder:atom) (body:co) (arg:tm) :=
 walk_co (add binder (union (names_co body) (names_tm arg))) (fun a=>a) nil 0
   (fun x site=>if Atom.eq_dec x binder then at_site_tm site arg else a_Var_f x) untouched_co body.
Definition open_co_wrt_co (body:co) (arg:co) :=
 walk_co (union (names_co body) (names_co arg)) (fun a=>a) nil 0 untouched_tm
   (fun i site k=>match Nat.compare i k with Lt=>g_Var_b i | Datatypes.Eq=>at_site_co site arg | Gt=>g_Var_b (Nat.pred i) end) body.
Definition alpha_co (p q:co) :=
 let avoid := union (names_co p) (names_co q) in
 walk_co avoid (fun a=>a) nil 0 untouched_tm untouched_co p =
 walk_co avoid (fun a=>a) nil 0 untouched_tm untouched_co q.
Definition instantiate_constraint (binder:atom) (body:constraint) (arg:tm) :=
 walk_constraint (add binder (union (names_constraint body) (names_tm arg))) (fun a=>a) nil 0
   (fun x site=>if Atom.eq_dec x binder then at_site_tm site arg else a_Var_f x) untouched_co body.
Definition open_constraint_wrt_co (body:constraint) (arg:co) :=
 walk_constraint (union (names_constraint body) (names_co arg)) (fun a=>a) nil 0 untouched_tm
   (fun i site k=>match Nat.compare i k with Lt=>g_Var_b i | Datatypes.Eq=>at_site_co site arg | Gt=>g_Var_b (Nat.pred i) end) body.
Definition alpha_constraint (p q:constraint) :=
 let avoid := union (names_constraint p) (names_constraint q) in
 walk_constraint avoid (fun a=>a) nil 0 untouched_tm untouched_co p =
 walk_constraint avoid (fun a=>a) nil 0 untouched_tm untouched_co q.
