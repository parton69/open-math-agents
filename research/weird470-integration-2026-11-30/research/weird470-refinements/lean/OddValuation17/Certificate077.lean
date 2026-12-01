import OddValuation17.Certificate076

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk616 : Certificate := (P (P (P (P (S (State.search 2093 2688 67 3) chunk615) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) (E (J 109 D) D))) D) (E (J 115 D) (E (J 117 D) D))) D) D) (E (J 131 D) (E (J 135 D) D))) (E (J 137 D) (E (J 141 D) D))) D) (E (J 155 D) (E (J 161 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 163 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) (E (J 117 D) D))) D) (E (J 123 D) (E (J 125 D) D))) D) D) (E (J 141 D) (E (J 145 D) D))) (E (J 149 D) (E (J 153 D) D))) D) (E (J 171 D) (E (J 177 D) D))) D) D) (E (J 225 D) (E (J 241 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) (E (J 155 D) D)) D) (E (J 179 D) D)) D) D) (E (J 241 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk616 : (State.search 2093 2688 59 3).Closed :=
  checkCertificate_sound cert_chunk616 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk617 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) (E (J 133 D) D))) D) D) (E (J 147 D) (E (J 149 D) D))) D) (E (J 161 D) (E (J 165 D) D))) D) D) (E (J 193 D) (E (J 199 D) D))) (E (J 207 D) (E (J 217 D) D))) D) (E (J 251 D) (E (J 265 D) D))) D) D) (E (J 395 D) (E (J 441 D) D))) (E (J 503 D) (E (J 587 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 223 D) D)) D) (E (J 275 D) D)) D) D) (E (J 457 D) D)) (E (J 611 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk617 : (State.power 2093 2688 53 1 2).Closed :=
  checkCertificate_sound cert_chunk617 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk618 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) (E (J 195 D) D))) D) D) (E (J 225 D) (E (J 231 D) D))) D) (E (J 259 D) (E (J 271 D) D))) D) D) (E (J 353 D) (E (J 379 D) D))) (E (J 409 D) (E (J 445 D) D))) D) (E (J 619 D) (E (J 717 D) D))) D) D) (E (J 5911 D) D))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 419 D) D)) (E (J 499 D) D)) D) (E (J 853 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk618 : (State.power 2093 2688 47 1 2).Closed :=
  checkCertificate_sound cert_chunk618 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk619 : Certificate := (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 145 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 235 D) D)) D) D) D) (E (J 301 D) (E (J 313 D) D))) D) D) (E (J 397 D) (E (J 421 D) D))) D) (E (J 521 D) (E (J 569 D) D))) D) D) (E (J 1125 D) (E (J 1423 D) D))) (E (J 1971 D) (E (J 3207 D) D))) D)) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 213 D) D)) D) (E (J 231 D) D)) (E (J 243 D) D)) D) (E (J 269 D) D)) D) D) D) (E (J 357 D) D)) D) D) (E (J 503 D) D)) D) (E (J 721 D) D)) D) D) (E (J 2781 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk619 : (State.power 2093 2688 43 1 2).Closed :=
  checkCertificate_sound cert_chunk619 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk620 : Certificate := (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 451 D) (E (J 479 D) D))) D) D) (E (J 709 D) (E (J 789 D) D))) D) (E (J 1239 D) (E (J 1541 D) D))) D) D)) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) D) D) D) D) D) D) (E (J 249 D) D)) D) (E (J 271 D) D)) (E (J 285 D) D)) D) (E (J 317 D) D)) (E (J 339 D) D)) D) (E (J 391 D) D)) D) D) D) (E (J 613 D) D)) D) D) (E (J 1207 D) D)) D) (E (J 4421 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk620 : (State.power 2093 2688 41 1 2).Closed :=
  checkCertificate_sound cert_chunk620 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk621 : Certificate := (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 191 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 205 D) D)) D) (E (J 213 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 237 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 281 D) D)) D) D) (E (J 311 D) D)) D) (E (J 337 D) D)) D) D) D) D) D) D) (E (J 499 D) D)) D) (E (J 593 D) D)) (E (J 661 D) D)) D) (E (J 867 D) D)) (E (J 1039 D) D)) D) (E (J 1791 D) (E (J 2207 D) D))) D) D)) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 353 D) D)) D) D) (E (J 399 D) D)) D) (E (J 441 D) D)) D) D) D) D) D) D) (E (J 773 D) D)) D) (E (J 1029 D) D)) (E (J 1247 D) D)) D) (E (J 2263 D) D)) (E (J 3975 D) D)) D)) (E (J 97 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk621 : (State.power 2093 2688 37 1 2).Closed :=
  checkCertificate_sound cert_chunk621 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk622 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 349 D) D)) D) D) D) D) (E (J 361 D) D)) D) D) (E (J 367 D) D)) D) D) D) D) D) D) (E (J 387 D) D)) D) (E (J 393 D) D)) (E (J 395 D) D)) D) (E (J 403 D) D)) D) D) D) D) D) D) (E (J 429 D) D)) D) D) D) D) (E (J 453 D) D)) (E (J 457 D) D)) D) (E (J 469 D) D)) D) D) (E (J 487 D) D)) (E (J 493 D) D)) D) D) (E (J 515 D) D)) D) D) (E (J 539 D) D)) D) D) (E (J 569 D) D)) D) D) D) D) (E (J 627 D) D)) (E (J 641 D) D)) D) D) (E (J 689 D) D)) D) (E (J 725 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk622 : (State.search 64883 86016 229 2).Closed :=
  checkCertificate_sound cert_chunk622 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk623 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 633 D) D)) D) D) D) (E (J 645 D) D)) D) (E (J 653 D) D)) D) D) D) (E (J 667 D) D)) D) D) D) D) D) (E (J 693 D) D)) D) (E (J 701 D) D)) (E (J 707 D) D)) D) (E (J 715 D) D)) D) D) D) (E (J 737 D) D)) D) D) (E (J 753 D) D)) D) (E (J 765 D) D)) D) D) (E (J 783 D) D)) (E (J 791 D) D)) D) D) D) D) (E (J 827 D) D)) (E (J 835 D) D)) D) D) D) D) (E (J 877 D) D)) D) D) D) (E (J 917 D) D)) D) (E (J 937 D) D)) D) D) D) (E (J 985 D) D)) D) D) (E (J 1027 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk623 : (State.search 60697 80640 383 2).Closed :=
  checkCertificate_sound cert_chunk623 _ (by decide +kernel)

end OddValuation17
