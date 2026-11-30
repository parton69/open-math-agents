import OddValuation17.Certificate084

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk680 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 107 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 133 D) D)) (E (J 145 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) (E (J 197 D) D)) (E (J 221 D) D)) D) D) (E (J 377 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P D D) (E (J 217 D) D)) D) D) (E (J 317 D) D)) (E (J 385 D) D)) D) D) (E (J 1403 D) D))) D)) (E (J 53 (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 287 D) D)) D) D) (E (J 491 D) D)) (E (J 671 D) D)) D) D)) D)) D) (E (J 63 (P (P (P (P (P D (E (J 471 D) D)) (E (J 575 D) D)) D) (E (J 1097 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk680 : (State.search 476749 609280 37 3).Closed :=
  checkCertificate_sound cert_chunk680 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk681 : Certificate := (P (P (P (P (S (State.search 15379 19040 37 4) chunk679) D) D) (E (P (P (S (State.search 476749 609280 37 3) chunk680) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 139 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 147 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P D D) (E (J 229 D) D)) D) D) (E (J 341 D) D)) (E (J 419 D) D)) D) D) (E (J 2017 D) D))) D)) D) (E (J 57 (P (P (P (P (P (P (P D (E (J 305 D) D)) D) (E (J 409 D) D)) D) D) (E (J 1009 D) D)) (E (J 2247 D) D))) D)) (E (J 61 (P (P (P (P (P (P D (E (J 393 D) D)) (E (J 463 D) D)) D) (E (J 753 D) D)) D) D)) D)) D) (E (J 73 (P D D)) D)) D) D) (E (J 117 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk681 : (State.search 15379 19040 29 4).Closed :=
  checkCertificate_sound cert_chunk681 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk682 : Certificate := (E (P (P (P (P (P (P (P (S (State.search 15379 19040 29 4) chunk681) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 (P (P (P D D) (E (J 1969 D) D)) D)) D)) (E (J 67 (P D D)) D)) D) D) (E (J 77 D) D)) D) D) (E (J 93 D) D)) D) (E (J 115 D) D)) (E (J 133 D) D)) D) (E (J 201 D) D)) D) D)) (E (J 33 D) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 163 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 555 D) D)) D)) (E (J 47 D) D))) (E (J 57 (P (P (P (P (P (P (P D (E (J 333 D) D)) D) (E (J 459 D) D)) D) D) (E (J 1379 D) D)) (E (J 5633 D) D))) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 117 D) D)) D)) D) D) (E (J 31 (P D D)) D)) D) (E (J 43 D) D)) (E (J 57 D) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk682 : (State.power 7 8 13 3 4).Closed :=
  checkCertificate_sound cert_chunk682 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk683 : Certificate := (P (P (P (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (S (State.power 7 8 23 1 4) chunk557)) D) (E (P (P (P (P (S (State.search 133 160 29 4) chunk559) D) D) (E (P (P (S (State.search 3059 3840 29 3) chunk562) D) D) (S (State.power 133 160 23 2 3) chunk564))) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) (E (P D D) D))) D) D) (E (P (P (P (P D D) (E (P (P D (E (J 59 D) D)) D) D)) D) D) D))) (S (State.power 2527 3048 29 1 3) chunk565)) D) D) (S (State.power 2527 3048 23 1 3) chunk567)) D) (E (P (S (State.search 48013 57920 23 4) chunk568) D) D)))) (E (S (State.search 119 144 19 4) chunk589) (S (State.power 7 8 17 2 4) chunk600))) D) (E (P (S (State.search 91 112 17 4) chunk657) D) (E (P (P (P (P (P (S (State.search 1183 1464 25 4) chunk666) (S (State.power 1183 1464 23 1 3) chunk671)) D) (E (J 41 (P (P (P (P (P (P (P (P (S (State.search 22477 29280 59 3) chunk676) D) D) (E (J 217 D) D)) D) D) (E (J 449 D) (E (J 563 D) D))) D) (E (J 3565 D) D))) (E (J 47 (P (P (P (P (P (P (P D (E (J 227 D) D)) (E (J 259 D) D)) D) D) (E (J 511 D) D)) D) D)) (E (J 47 D) D)))) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 20111 26352 91 3) chunk678) (E (J 159 (P D D)) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 291 D) D)) D) (E (J 385 D) D)) D) D) (E (J 873 D) D)) (E (J 1671 D) D)) D)) (E (J 69 D) (E (J 71 D) D)))) D) (S (State.power 7 8 13 3 4) chunk682))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk683 : (State.search 7 8 13 5).Closed :=
  checkCertificate_sound cert_chunk683 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk684 : Certificate := (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E D D)) D) D) D))) (E (P (P (P (P D (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 77 D) D))) (E (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) (E (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk684 : (State.power 77 96 47 1 3).Closed :=
  checkCertificate_sound cert_chunk684 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk685 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D (E (J 73 D) D))) D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) (E (J 85 D) D))) (E (J 87 D) (E (J 89 D) D))) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk685 : (State.search 3311 4224 53 3).Closed :=
  checkCertificate_sound cert_chunk685 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk686 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 173 D) D)) D) D) (E (J 257 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk686 : (State.search 142373 181728 47 3).Closed :=
  checkCertificate_sound cert_chunk686 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk687 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (J 65 D) (E (J 65 D) D))) (E (P (P D D) (E (J 65 D) D)) D))) D) D) (E (P (P (P D (E (P (P D D) (E (J 67 D) D)) D)) D) D) D))) D) D) (S (State.power 77 96 47 1 3) chunk684)) D) (E (P (P (P (P (S (State.search 3311 4224 53 3) chunk685) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 105 D) (E (J 107 D) D))) (E (J 109 D) (E (J 111 D) D))) D) (E (J 121 D) (E (J 123 D) D))) D) D) (E (J 145 D) (E (J 151 D) D))) (E (J 159 D) (E (J 165 D) D))) D) D) (E (J 227 D) (E (J 247 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 171 D) D)) D) D) (E (J 251 D) D)) D) D) D))) D) (E (P (S (State.search 142373 181728 47 3) chunk686) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk687 : (State.search 77 96 43 4).Closed :=
  checkCertificate_sound cert_chunk687 _ (by decide +kernel)

end OddValuation17
