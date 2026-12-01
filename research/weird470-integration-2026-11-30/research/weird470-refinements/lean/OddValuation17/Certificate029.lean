import OddValuation17.Certificate028

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk232 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 283 D) D)) D) (E (J 287 D) D)) D) D) (E (J 293 D) D)) (E (J 297 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 321 D) D)) D) D) D) D) (E (J 339 D) D)) (E (J 343 D) D)) D) D) (E (J 357 D) D)) D) (E (J 367 D) D)) (E (J 371 D) D)) D) (E (J 383 D) D)) D) D) D) D) D) (E (J 425 D) D)) D) D) D) D) D) (E (J 483 D) D)) (E (J 495 D) D)) D) (E (J 523 D) D)) (E (J 537 D) D)) D) D) D) D) (E (J 635 D) D)) (E (J 661 D) D)) D) D) (E (J 759 D) D)) D) D) (E (J 899 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk232 : (State.search 44785 59292 167 2).Closed :=
  checkCertificate_sound cert_chunk232 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk233 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 425 D) D)) (E (J 427 D) D)) D) D) D) D) (E (J 439 D) D)) D) D) D) (E (J 449 D) D)) D) (E (J 453 D) D)) D) D) D) (E (J 465 D) D)) D) D) (E (J 473 D) D)) D) (E (J 479 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 499 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 529 D) D)) D) (E (J 537 D) D)) (E (J 543 D) D)) D) D) D) D) (E (J 569 D) D)) D) D) (E (J 587 D) D)) D) D) D) D) D) D) (E (J 637 D) D)) D) (E (J 653 D) D)) (E (J 663 D) D)) D) (E (J 681 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk233 : (State.search 39715 52704 305 2).Closed :=
  checkCertificate_sound cert_chunk233 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk234 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 845 1098 83 3) chunk225) D) (S (State.power 845 1098 79 1 2) chunk226)) D) D) (S (State.power 845 1098 73 1 2) chunk227)) (S (State.power 845 1098 71 1 2) chunk228)) D) (S (State.power 845 1098 67 1 2) chunk229)) D) D) (S (State.power 845 1098 61 1 2) chunk230)) (S (State.power 845 1098 59 1 2) chunk231)) D) D) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 44785 59292 167 2) chunk232) D) (E (J 1037 D) D)) D) D) (E (J 1367 D) D)) D) D) (E (J 2081 D) D)) (E (J 2551 D) D)) D) D) D) D)) (E (J 147 D) D))) D) D) (E (J 211 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 39715 52704 305 2) chunk233) D) D) D) D) D) (E (J 761 D) D)) D) D) D) D) (E (J 839 D) D)) (E (J 857 D) D)) D) (E (J 895 D) D)) D) D) (E (J 965 D) D)) (E (J 991 D) D)) D) D) (E (J 1081 D) D)) D) D) (E (J 1195 D) D)) D) D) (E (J 1345 D) D)) D) D) D) D) (E (J 1727 D) D)) (E (J 1837 D) D)) D) D) (E (J 2287 D) D)) D) (E (J 2759 D) D)) (E (J 3085 D) D)) D) (E (J 4075 D) D)) D) D) D) D) D)) (E (J 233 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk234 : (State.search 845 1098 47 3).Closed :=
  checkCertificate_sound cert_chunk234 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk235 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 909 D) D)) D) D) (E (J 925 D) D)) D) D) D) D) (E (J 951 D) D)) D) D) (E (J 967 D) D)) (E (J 973 D) D)) D) D) (E (J 991 D) D)) D) D) (E (J 1009 D) D)) D) D) D) D) (E (J 1045 D) D)) D) D) (E (J 1067 D) D)) D) D) D) D) D) D) D) D) (E (J 1145 D) D)) (E (J 1155 D) D)) D) D) D) D) D) (E (J 1217 D) D)) D) D) (E (J 1253 D) D)) D) (E (J 1279 D) D)) D) D) D) (E (J 1335 D) D)) D) (E (J 1365 D) D)) D) D) D) (E (J 1433 D) D)) D) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk235 : (State.search 36335 48312 469 2).Closed :=
  checkCertificate_sound cert_chunk235 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk236 : Certificate := (E (J 357 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 36335 48312 469 2) chunk235) (E (J 1551 D) D)) D) (E (J 1597 D) D)) (E (J 1621 D) D)) D) (E (J 1673 D) D)) D) D) D) (E (J 1789 D) D)) D) D) (E (J 1891 D) D)) D) (E (J 1967 D) D)) D) D) (E (J 2097 D) D)) (E (J 2145 D) D)) D) D) D) D) (E (J 2433 D) D)) (E (J 2501 D) D)) D) D) D) D) (E (J 2927 D) D)) D) D) D) (E (J 3413 D) D)) D) (E (J 3733 D) D)) D) D) D) (E (J 4625 D) D)) D) D) (E (J 5681 D) D)) D) (E (J 6733 D) D)) D) D) (E (J 9417 D) D)) D) D) (E (J 16005 D) D)) D) D) D) (E (J 519669 D) D))) (E (J 441 D) (E (J 445 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk236 : (State.power 845 1098 43 1 2).Closed :=
  checkCertificate_sound cert_chunk236 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk237 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) (E (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 145 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 191 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk237 : (State.search 10985 14280 97 3).Closed :=
  checkCertificate_sound cert_chunk237 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk238 : Certificate := (P (P (P (P (P (P (P (S (State.search 10985 14280 97 3) chunk237) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 453 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk238 : (State.search 10985 14280 83 3).Closed :=
  checkCertificate_sound cert_chunk238 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk239 : Certificate := (P (P (P (P (P (S (State.search 10985 14280 83 3) chunk238) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) D) D) (E (J 177 D) D)) (E (J 181 D) D)) D) D) (E (J 193 D) D)) D) (E (J 203 D) D)) D) D) D) D) D) D) (E (J 251 D) D)) D) (E (J 275 D) D)) (E (J 287 D) D)) D) (E (J 321 D) D)) (E (J 341 D) D)) D) (E (J 397 D) D)) D) D) D) (E (J 625 D) D)) D) D) (E (J 1253 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 255 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 381 D) D)) (E (J 409 D) D)) D) (E (J 479 D) D)) (E (J 527 D) D)) D) (E (J 671 D) D)) D) D) D) (E (J 1743 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk239 : (State.search 10985 14280 73 3).Closed :=
  checkCertificate_sound cert_chunk239 _ (by decide +kernel)

end OddValuation17
