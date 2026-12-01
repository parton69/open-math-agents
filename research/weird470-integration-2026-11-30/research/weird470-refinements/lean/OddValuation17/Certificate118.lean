import OddValuation17.Certificate117

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk944 : Certificate := (E (P (P (S (State.search 5365 6840 43 3) chunk942) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) (E (J 145 D) D))) (E (J 149 D) (E (J 153 D) D))) D) (E (J 169 D) (E (J 177 D) D))) D) D) (E (J 225 D) (E (J 239 D) D))) (E (J 257 D) (E (J 277 D) D))) D) D) (E (J 499 D) (E (J 605 D) D))) D) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 259 D) D)) (E (J 303 D) D)) D) D) (E (J 703 D) D)) D)) D))) D) (E (P (P (S (State.search 198505 253260 43 3) chunk943) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 157 D) D)) (E (J 167 D) D)) D) (E (J 193 D) D)) D) D) (E (J 269 D) D)) (E (J 315 D) D)) D) D) (E (J 775 D) D)) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk944 : (State.power 145 180 37 1 3).Closed :=
  checkCertificate_sound cert_chunk944 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk945 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (P (P D (E (J 93 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) (E (J 107 D) D))) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) (E (J 115 D) D))) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk945 : (State.search 4495 5760 59 3).Closed :=
  checkCertificate_sound cert_chunk945 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk946 : Certificate := (P (P (P (P (P (P (S (State.search 4495 5760 59 3) chunk945) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) (E (J 135 D) (E (J 137 D) D))) (E (J 141 D) (E (J 145 D) D))) D) (E (J 161 D) (E (J 167 D) D))) D) D) (E (J 209 D) (E (J 223 D) D))) (E (J 237 D) (E (J 255 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) D))) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 197 D) (E (J 205 D) D))) (E (J 213 D) (E (J 223 D) D))) D) (E (J 259 D) (E (J 275 D) D))) D) D) (E (J 417 D) (E (J 469 D) D))) (E (J 541 D) (E (J 637 D) D))) D) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 237 D) D)) D) (E (J 293 D) D)) D) D) (E (J 511 D) D)) (E (J 711 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk946 : (State.search 4495 5760 47 3).Closed :=
  checkCertificate_sound cert_chunk946 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk947 : Certificate := (P (P (P (S (State.search 4495 5760 47 3) chunk946) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) (E (J 341 D) D))) (E (J 365 D) (E (J 393 D) D))) D) (E (J 525 D) (E (J 593 D) D))) D) D) (E (J 2173 D) (E (J 5105 D) D)))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 199 D) D)) D) D) (E (J 237 D) D)) D) (E (J 277 D) D)) D) D) (E (J 387 D) D)) (E (J 453 D) D)) D) (E (J 725 D) D)) D) D)) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 225 D) D)) D) D) (E (J 275 D) D)) D) (E (J 329 D) (E (J 347 D) D))) D) D) (E (J 497 D) (E (J 549 D) D))) (E (J 615 D) (E (J 699 D) D))) D) (E (J 1253 D) (E (J 1729 D) D))) D)) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 209 D) D)) D) D) D) (E (J 259 D) D)) D) D) (E (J 327 D) D)) D) (E (J 407 D) D)) D) D) (E (J 701 D) D)) (E (J 955 D) D)) D) (E (J 4607 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk947 : (State.search 4495 5760 41 3).Closed :=
  checkCertificate_sound cert_chunk947 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk948 : Certificate := (P (P (P (P (S (State.search 4495 5760 41 3) chunk947) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 191 D) D)) D) D) D) D) D) D) (E (J 235 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 535 D) D)) D) D) (E (J 937 D) D)) D) (E (J 2159 D) (E (J 3277 D) D))) D)) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 375 D) D)) (E (J 403 D) D)) D) (E (J 481 D) D)) D) D) D) (E (J 863 D) D)) D) D) (E (J 2817 D) D)) D)) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk948 : (State.search 4495 5760 33 3).Closed :=
  checkCertificate_sound cert_chunk948 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk949 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 267 D) D)) (E (J 311 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk949 : (State.search 139345 178740 53 3).Closed :=
  checkCertificate_sound cert_chunk949 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk950 : Certificate := (P (P (P (P (P (P (S (State.search 139345 178740 53 3) chunk949) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (J 247 D) D)) (E (J 273 D) D)) D) (E (J 353 D) D)) D) D) (E (J 719 D) D)) (E (J 1187 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 267 D) D)) D) (E (J 319 D) D)) D) D) (E (J 473 D) D)) (E (J 579 D) D)) D) (E (J 1113 D) D)) D)) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 291 D) D)) D) D) (E (J 379 D) D)) D) (E (J 493 D) D)) D) D) (E (J 999 D) D)) (E (J 1615 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk950 : (State.search 139345 178740 41 3).Closed :=
  checkCertificate_sound cert_chunk950 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk951 : Certificate := (P (P (P (P (P (P (S (State.search 145 180 43 4) chunk938) (E (P (P (S (State.search 5945 7560 47 3) chunk939) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) (E (J 93 D) D))) (E (J 95 D) (E (J 97 D) D))) D) (E (J 105 D) (E (J 107 D) D))) D) D) (E (J 123 D) (E (J 127 D) D))) (E (J 131 D) (E (J 137 D) D))) D) D) (E (J 175 D) (E (J 187 D) D))) D) D) (E (J 301 D) (E (J 347 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 131 D) D)) (E (J 141 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 357 D) D)) D) D))) (E (S (State.search 243745 310140 43 3) chunk940) D))) D) (S (State.power 145 180 37 1 3) chunk944)) D) D) (E (S (State.search 4495 5760 33 3) chunk948) (E (P (P (P (P (S (State.search 139345 178740 41 3) chunk950) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 309 D) D)) D) (E (J 345 D) D)) (E (J 365 D) D)) D) (E (J 421 D) D)) (E (J 457 D) D)) D) (E (J 561 D) D)) D) D) D) (E (J 1161 D) D)) D) D) (E (J 17159 D) D))) D)) D) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk951 : (State.search 145 180 31 4).Closed :=
  checkCertificate_sound cert_chunk951 _ (by decide +kernel)

end OddValuation17
