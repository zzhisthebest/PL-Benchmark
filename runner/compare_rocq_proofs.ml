(* Compare MathComp's opaque terms across builds that number universes differently. *)

module Level = Univ.Level

let load file =
  let segment : Opaqueproof.opaque_proofterm option array ObjFile.id =
    ObjFile.make_id "opaques"
  in
  let input = ObjFile.open_in ~file in
  Fun.protect ~finally:(fun () -> ObjFile.close_in input) (fun () ->
    fst (ObjFile.marshal_in_segment input ~segment))

let forward = ref Level.Map.empty
let reverse = ref Level.Map.empty

let equal_level a b =
  match Level.Map.find_opt a !forward, Level.Map.find_opt b !reverse with
  | Some b', Some a' -> Level.equal a a' && Level.equal b b'
  | None, None ->
    begin match Level.name a, Level.name b with
    | Some name, Some name' ->
      let path, process, _ = Univ.UGlobal.repr name in
      let path', process', _ = Univ.UGlobal.repr name' in
      let mathcomp_level =
        String.starts_with ~prefix:"mathcomp.ssreflect." (Names.DirPath.to_string path)
      in
      if Names.DirPath.equal path path' && String.equal process process' &&
         (Level.equal a b || mathcomp_level) then begin
        forward := Level.Map.add a b !forward;
        reverse := Level.Map.add b a !reverse;
        true
      end else false
    | _ -> Level.equal a b
    end
  | _ -> false

let equal_universe a b =
  let a = Univ.Universe.repr a and b = Univ.Universe.repr b in
  List.length a = List.length b &&
  List.for_all2 (fun (a, i) (b, j) -> i = j && equal_level a b) a b

let equal_sort a b =
  match a, b with
  | Sorts.Type a, Sorts.Type b -> equal_universe a b
  | Sorts.QSort (qa, a), Sorts.QSort (qb, b) ->
    Sorts.QVar.equal qa qb && equal_universe a b
  | _ -> Sorts.equal a b

let equal_instance _ a b =
  let qa, a = UVars.Instance.to_array a and qb, b = UVars.Instance.to_array b in
  Array.length qa = Array.length qb && Array.length a = Array.length b &&
  Array.for_all2 Sorts.Quality.equal qa qb && Array.for_all2 equal_level a b

let rec equal_term n a b =
  Constr.compare_head_gen equal_instance equal_sort (fun _ _ -> false) equal_term n a b

let compare_files original rebuilt =
  let original_proofs = load original and rebuilt_proofs = load rebuilt in
  if Array.length original_proofs <> Array.length rebuilt_proofs then
    failwith ("Different number of opaque proofs in " ^ rebuilt);
  Array.iteri (fun index original_proof ->
    match original_proof, rebuilt_proofs.(index) with
    | None, None -> ()
    | Some (a, ua), Some (b, ub) when ua = ub && equal_term 0 a b -> ()
    | _ -> failwith (Printf.sprintf "Opaque proof %d differs in %s" index rebuilt)
  ) original_proofs;
  Array.length original_proofs

let () =
  let files = (Array.length Sys.argv - 1) / 2 in
  let proofs = ref 0 in
  for i = 0 to files - 1 do
    proofs := !proofs + compare_files Sys.argv.(2 * i + 1) Sys.argv.(2 * i + 2)
  done;
  Printf.printf "Matched %d MathComp opaque proofs with consistent universe renumbering\n" !proofs
