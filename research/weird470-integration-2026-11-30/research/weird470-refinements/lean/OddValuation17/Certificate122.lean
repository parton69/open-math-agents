import OddValuation17.Certificate121

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk976 : Certificate := (P (P (P (P (S (State.search 3565 4608 67 3) chunk975) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 275 D) D)) D) D) (E (J 355 D) D)) D) (E (J 451 D) D)) D) D) (E (J 843 D) (E (J 999 D) D))) (E (J 1241 D) (E (J 1639 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P D D) (E (J 513 D) D)) D) D) (E (J 1085 D) D)) (E (J 1847 D) D)) D)) D))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 151 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 325 D) D)) D) D) (E (J 441 D) D)) D) (E (J 599 D) D)) D) D) (E (J 1563 D) (E (J 2201 D) D))) (E (J 3863 D) (E (J 15809 D) D)))) (E (J 71 (P (P (P (P (P (P D (E (J 503 D) D)) D) (E (J 723 D) D)) D) D) (E (J 2801 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk976 : (State.search 3565 4608 59 3).Closed :=
  checkCertificate_sound cert_chunk976 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk977 : Certificate := (P (P (P (P (P (P (S (State.search 3565 4608 59 3) chunk976) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 165 D) D)) D) D) (E (J 173 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 193 D) D)) (E (J 197 D) D)) D) D) (E (J 209 D) D)) D) (E (J 221 D) D)) D) D) D) D) D) D) (E (J 281 D) D)) D) (E (J 309 D) D)) (E (J 327 D) D)) D) (E (J 371 D) D)) (E (J 399 D) D)) D) (E (J 475 D) D)) D) D) D) (E (J 843 D) D)) D) D) (E (J 2605 D) D)) D)) (E (J 81 (P (P (P (P D (E (J 1193 D) D)) D) D) (E (J 28951 D) D))) D))) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) (E (J 257 D) D)) D) D) (E (J 273 D) D)) D) D) (E (J 293 D) D)) (E (J 301 D) D)) D) D) D) D) (E (J 353 D) D)) (E (J 367 D) D)) D) D) (E (J 417 D) D)) D) (E (J 463 D) D)) D) D) D) D) D) D) (E (J 841 D) D)) D) (E (J 1153 D) D)) (E (J 1435 D) D)) D) (E (J 2967 D) D)) (E (J 6825 D) D))) (E (J 103 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk977 : (State.search 3565 4608 47 3).Closed :=
  checkCertificate_sound cert_chunk977 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk978 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 255 D) D)) (E (J 257 D) D)) D) D) (E (J 265 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 279 D) D)) D) D) D) D) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 327 D) D)) (E (J 333 D) D)) D) (E (J 345 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 401 D) D)) D) D) (E (J 435 D) D)) D) D) (E (J 477 D) D)) D) (E (J 513 D) D)) D) D) (E (J 583 D) D)) D) D) (E (J 683 D) D)) (E (J 727 D) D)) D) D) D) D) (E (J 1117 D) D)) (E (J 1265 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk978 : (State.search 153295 202752 133 2).Closed :=
  checkCertificate_sound cert_chunk978 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk979 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 291 D) D)) (E (J 293 D) D)) D) (E (J 297 D) D)) D) D) (E (J 305 D) D)) (E (J 307 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 335 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 359 D) D)) D) D) (E (J 373 D) D)) D) (E (J 385 D) D)) (E (J 391 D) D)) D) (E (J 403 D) D)) D) D) D) D) D) (E (J 449 D) D)) D) D) D) D) D) (E (J 515 D) D)) (E (J 529 D) D)) D) (E (J 559 D) D)) (E (J 577 D) D)) D) D) D) D) (E (J 691 D) D)) (E (J 723 D) D)) D) D) (E (J 839 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk979 : (State.search 146165 193536 173 2).Closed :=
  checkCertificate_sound cert_chunk979 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk980 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 563 D) D)) D) (E (J 571 D) D)) D) D) (E (J 585 D) D)) D) D) (E (J 601 D) D)) D) D) D) (E (J 623 D) D)) D) D) (E (J 643 D) D)) D) (E (J 657 D) D)) (E (J 663 D) D)) D) D) D) D) (E (J 703 D) D)) D) D) (E (J 731 D) D)) D) D) D) D) D) D) (E (J 809 D) D)) D) (E (J 837 D) D)) (E (J 851 D) D)) D) (E (J 883 D) D)) D) D) D) D) D) D) (E (J 1023 D) D)) D) D) D) D) (E (J 1167 D) D)) (E (J 1203 D) D)) D) (E (J 1281 D) D)) D) D) (E (J 1427 D) D)) (E (J 1485 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk980 : (State.search 131905 175104 269 2).Closed :=
  checkCertificate_sound cert_chunk980 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk981 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 145 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 259 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 171 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 245 D) D)) D) (E (J 287 D) D)) D) D) (E (J 407 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 615 D) D)) (E (J 803 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk981 : (State.search 110515 142992 67 3).Closed :=
  checkCertificate_sound cert_chunk981 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk982 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 110515 142992 67 3) chunk981) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 383 D) D)) D) D) (E (J 553 D) D)) D) (E (J 829 D) D)) D) D) (E (J 5603 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 335 D) D)) D) D) D) (E (J 483 D) D)) D) D) (E (J 793 D) D)) D) (E (J 1517 D) D)) D)) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P D (E (J 487 D) D)) D) (E (J 591 D) D)) (E (J 667 D) D)) D) (E (J 911 D) D)) D) D) D) (E (J 5579 D) D))) D)) D) D) (E (J 109 (P D D)) D)) D) (E (J 141 D) D)) (E (J 167 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk982 : (State.search 110515 142992 41 3).Closed :=
  checkCertificate_sound cert_chunk982 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk983 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 107 D) D)) D)) D) (E (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk983 : (State.search 3335 4320 79 3).Closed :=
  checkCertificate_sound cert_chunk983 _ (by decide +kernel)

end OddValuation17
