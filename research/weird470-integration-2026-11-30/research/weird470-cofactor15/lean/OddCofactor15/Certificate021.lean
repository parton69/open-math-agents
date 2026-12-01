import OddCofactor15.Certificate020
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk168 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 317 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 363 D) D)) D) (E (J 425 D) D)) D) D) D) (E (J 699 D) D)) D) D) D)) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P D (E (J 427 D) D)) (E (J 465 D) D)) D) (E (J 573 D) D)) D) D) D) (E (J 1207 D) D)) D) D) (E (J 40347 D) D))) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P D D) (E (J 761 D) D)) (E (J 891 D) D)) D) (E (J 1393 D) D)) D) D) D)) D)) (E (J 93 (P (P (P (P (P (P (P D (E (J 775 D) D)) D) (E (J 1073 D) D)) (E (J 1349 D) D)) D) (E (J 2967 D) D)) D)) D)) D) (E (J 101 (P (P (P (P D (E (J 1581 D) D)) (E (J 2163 D) D)) D) (E (J 9731 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk168 : (State.search 1771 2304 67 3).Closed :=
  checkCertificate_sound cert_chunk168 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk169 : Certificate := (E (J 13 (P (P (P (P (P (P (P (S (State.search 77 96 29 4) chunk167) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1771 2304 67 3) chunk168) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 627 D) D)) (E (J 2073 D) D))) (E (J 43 D) D))) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) (E (J 257 D) D)) D) (E (J 305 D) D)) D) D) (E (J 445 D) D)) (E (J 537 D) D)) D) (E (J 969 D) D)) D) D)) (E (J 75 D) (E (J 75 D) D)))) (E (J 99 (P (P D (E (J 3133 D) D)) (E (J 7771 D) D))) (E (J 147 D) (E (J 151 D) D)))) D)) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 79 D) D)) D)) D) (E (P (P (P (P D D) (E (J 99 D) D)) (E (J 111 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P D (E (J 145 D) D)) D) (E (J 205 D) D)) (E (J 265 D) D)) D) (E (J 849 D) D))) D)) (E (J 37 (P (P (P (P (P D (E (J 215 D) D)) D) (E (J 369 D) D)) (E (J 627 D) D)) D)) D)) D) D) (E (J 57 D) D)) D) (E (J 119 D) (E (J 175 D) D))) (E (J 409 D) D))) (E (J 15 (P (P (P (P D (E (J 59 D) D)) D) (E (J 129 D) D)) (E (J 569 D) D))) (E (J 15 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk169 : (State.power 7 8 11 1 4).Closed :=
  checkCertificate_sound cert_chunk169 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk170 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 59 D) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P D (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P (P D (E (J 63 D) D)) D) D)) (E (P (P (P D (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 107 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) (E (J 189 D) D)) (E (J 241 D) D)) D) (E (J 635 D) D)) D)) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk170 : (State.search 1127 1368 27 4).Closed :=
  checkCertificate_sound cert_chunk170 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk171 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 75 D) D)) D) (E (J 87 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 107 D) D)) D) D)) (E (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 157 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) D) (E (J 267 D) D)) (E (J 377 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P D (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 625 D) D)) (E (J 2039 D) D))) D)) D) D) (E (J 49 (P (P (P D D) (E (J 1225 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk171 : (State.search 931 1140 29 4).Closed :=
  checkCertificate_sound cert_chunk171 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk172 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D (E (J 117 D) D)) D) D)) (E (P (P (P (P D D) (E (J 133 D) D)) D) (E (J 181 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 285 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 417 D) D)) D) (E (J 2187 D) D)) D)) D) (E (J 47 (P (P (P D (E (J 457 D) D)) D) D)) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 741 D) D)) D) D)) (E (J 45 (P (P (P (P D (E (J 383 D) D)) D) D) (E (J 4161 D) D))) D)) D) (E (J 51 (P (P D D) (E (J 32439 D) D))) D)) D) D) (E (J 71 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk172 : (State.search 833 1026 29 4).Closed :=
  checkCertificate_sound cert_chunk172 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk173 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (S (State.search 1127 1368 27 4) chunk170) D) D)) D) (E (P (P (P (P (S (State.search 931 1140 29 4) chunk171) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 351 D) D)) D) D) D)) D) (E (J 49 (P (P D (E (J 1091 D) D)) D)) D)) (E (J 53 (P D D)) D)) D) (E (J 61 D) D)) D) D) (E (J 91 D) D)) (E (J 113 D) D)) D) D) D)) D) (E (P D D) D))) (E (P (P (P (P (P (S (State.search 833 1026 29 4) chunk172) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 97 D) D)) D) D) (E (J 199 D) D)) (E (J 351 D) D)) D)) D)) D) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) D) (E (J 143 D) D)) D) (E (J 199 D) D)) (E (J 255 D) D)) D) (E (J 749 D) D))) (E (J 37 D) D))) (E (P (P D D) (E (J 39 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk173 : (State.search 49 57 17 5).Closed :=
  checkCertificate_sound cert_chunk173 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk174 : Certificate := (P (P (S (State.search 49 57 17 5) chunk173) D) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 57 D) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P D (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 103 D) D)) D) (E (J 129 D) D)) (E (J 153 D) D)) D) (E (J 253 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P D D) D) (E (J 133 D) D)) D) (E (J 181 D) D)) (E (J 229 D) D)) D) (E (J 563 D) D)) D)) D)) D) D) (E (J 49 (P (P (P D D) (E (J 915 D) D)) D)) D)) D) (E (J 89 D) (E (J 117 D) D))) (E (J 191 D) (E (J 519 D) D)))) (E (J 17 (P (P (P (P D D) (E (J 69 D) D)) D) (E (J 179 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk174 : (State.search 49 57 13 5).Closed :=
  checkCertificate_sound cert_chunk174 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk175 : Certificate := (E (P (P (S (State.search 49 57 13 5) chunk174) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 183 D) D)) D) D)) (E (P (P (P (P D D) (E (J 231 D) D)) D) (E (J 423 D) D)) D)) D) (E (J 43 (P (P (P D D) (E (J 581 D) D)) D)) D)) D) D) (E (J 55 D) D)) (E (J 63 D) D)) D) D) (E (J 143 D) (E (J 195 D) D))) D)) (E (J 23 (P (P D D) D)) (E (J 23 D) D)))) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (P (P (P D (E (J 159 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 27 (P D (E (J 3043 D) D))) D)) D) (E (J 37 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P (P D (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 115 D) D)) (E (J 371 D) D))) (E (J 17 D) D))) (E (J 19 (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 227 D) D)) D)) (E (J 23 D) D))) D) (E (P (P (P (P D D) (E (J 15 (P D (E (J 429 D) D))) D)) (E (J 19 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk175 : (State.power 1 1 7 2 5).Closed :=
  checkCertificate_sound cert_chunk175 _ (by decide +kernel)

end OddCofactor15
