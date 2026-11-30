import OddValuation17.Certificate087

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk704 : Certificate := (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) (E (J 463 D) D)) (E (J 501 D) D)) D) (E (J 613 D) D)) (E (J 693 D) D)) D) (E (J 965 D) D)) D) D) D) (E (J 8349 D) D))) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 525 D) D)) D) (E (J 633 D) D)) (E (J 709 D) D)) D) (E (J 951 D) D)) (E (J 1163 D) D)) D) (E (J 2193 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk704 : (State.power 2387 3072 41 1 2).Closed :=
  checkCertificate_sound cert_chunk704 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk705 : Certificate := (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 311 D) D)) (E (J 317 D) D)) D) D) (E (J 337 D) D)) D) D) (E (J 363 D) D)) D) (E (J 383 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 471 D) D)) (E (J 491 D) D)) D) D) D) D) (E (J 643 D) D)) (E (J 689 D) D)) D) D) (E (J 895 D) D)) D) (E (J 1137 D) D)) D) D) D) D) D) D)) (E (J 123 (P (P (P (P D (E (J 2457 D) D)) D) (E (J 5945 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk705 : (State.power 2387 3072 37 1 2).Closed :=
  checkCertificate_sound cert_chunk705 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk706 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk706 : (State.search 73997 95328 67 3).Closed :=
  checkCertificate_sound cert_chunk706 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk707 : Certificate := (P (P (P (P (S (State.search 73997 95328 67 3) chunk706) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 155 D) D)) D) D) (E (J 179 D) D)) D) (E (J 199 D) D)) D) D) (E (J 251 D) D)) (E (J 279 D) D)) D) (E (J 361 D) D)) D) D) (E (J 759 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk707 : (State.search 73997 95328 59 3).Closed :=
  checkCertificate_sound cert_chunk707 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk708 : Certificate := (P (P (P (P (P (P (S (State.search 73997 95328 59 3) chunk707) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 321 D) D)) D) D) (E (J 479 D) D)) (E (J 587 D) D)) D) (E (J 1141 D) D)) D)) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 221 D) D)) D) (E (J 237 D) D)) (E (J 247 D) D)) D) (E (J 273 D) D)) (E (J 287 D) D)) D) (E (J 325 D) D)) D) D) D) (E (J 463 D) D)) D) D) (E (J 739 D) D)) D) (E (J 1331 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk708 : (State.search 73997 95328 47 3).Closed :=
  checkCertificate_sound cert_chunk708 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk709 : Certificate := (P (P (P (P (P (P (S (State.search 73997 95328 47 3) chunk708) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) D) (E (J 281 D) D)) D) D) D) D) D) D) (E (J 387 D) D)) D) (E (J 441 D) D)) (E (J 477 D) D)) D) (E (J 577 D) D)) (E (J 649 D) D)) D) (E (J 879 D) D)) D) D) D) (E (J 4541 D) D))) D)) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 373 D) D)) D) (E (J 409 D) D)) D) D) D) D) D) D) (E (J 677 D) D)) D) (E (J 867 D) D)) (E (J 1017 D) D)) D) (E (J 1603 D) D)) (E (J 2307 D) D)) D) (E (J 34477 D) D))) D)) D) (E (J 129 (P (P (P (P (P D (E (J 1829 D) D)) (E (J 2261 D) D)) D) D) (E (J 9073 D) D))) (E (J 141 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk709 : (State.search 73997 95328 35 3).Closed :=
  checkCertificate_sound cert_chunk709 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk710 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) (E (J 145 D) D))) D) D) (E (P (P (P (P (P (P D D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) (E (J 153 D) D))) D) D) (E (J 177 D) (E (J 183 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk710 : (State.search 2233 2880 71 3).Closed :=
  checkCertificate_sound cert_chunk710 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk711 : Certificate := (P (P (P (P (P (S (State.search 2233 2880 71 3) chunk710) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) (E (J 159 D) D))) D) (E (J 171 D) (E (J 175 D) D))) D) D) (E (J 207 D) (E (J 215 D) D))) (E (J 225 D) (E (J 235 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 161 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 237 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) (E (J 205 D) D))) D) (E (J 227 D) (E (J 235 D) D))) D) D) (E (J 297 D) (E (J 313 D) D))) (E (J 333 D) (E (J 357 D) D))) D) (E (J 463 D) (E (J 515 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 181 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) (E (J 367 D) D)) D) (E (J 527 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk711 : (State.search 2233 2880 61 3).Closed :=
  checkCertificate_sound cert_chunk711 _ (by decide +kernel)

end OddValuation17
