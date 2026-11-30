import OddValuation17.Certificate072

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk584 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 813 D) D)) (E (J 817 D) D)) D) D) D) D) D) (E (J 849 D) D)) D) D) (E (J 867 D) D)) D) (E (J 879 D) D)) D) D) D) (E (J 905 D) D)) D) (E (J 919 D) D)) D) D) D) (E (J 949 D) D)) D) D) D) D) D) (E (J 999 D) D)) D) (E (J 1017 D) D)) (E (J 1027 D) D)) D) (E (J 1049 D) D)) D) D) D) (E (J 1093 D) D)) D) D) (E (J 1129 D) D)) D) (E (J 1157 D) D)) D) D) (E (J 1201 D) D)) (E (J 1217 D) D)) D) D) D) D) (E (J 1303 D) D)) (E (J 1323 D) D)) D) D) D) D) (E (J 1433 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk584 : (State.search 52003 69120 409 2).Closed :=
  checkCertificate_sound cert_chunk584 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk585 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 301 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk585 : (State.search 42959 54864 47 3).Closed :=
  checkCertificate_sound cert_chunk585 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk586 : Certificate := (P (P (P (S (State.search 42959 54864 47 3) chunk585) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 261 D) D)) (E (J 305 D) D)) D) D) (E (J 719 D) D)) D)) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 143 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) D)) (E (J 201 D) D)) D) (E (J 239 D) D)) D) D) (E (J 369 D) D)) (E (J 461 D) D)) D) D) (E (J 3557 D) D))) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk586 : (State.search 42959 54864 41 3).Closed :=
  checkCertificate_sound cert_chunk586 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk587 : Certificate := (P (P (P (P (P (S (State.search 42959 54864 41 3) chunk586) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) (E (J 357 D) D)) (E (J 413 D) D)) D) (E (J 629 D) D)) D) D) (E (J 7037 D) D))) (E (J 63 D) D))) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) (E (J 269 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) D) (E (J 397 D) D)) D) (E (J 457 D) D)) (E (J 495 D) D)) D) (E (J 601 D) D)) (E (J 679 D) D)) D) (E (J 937 D) D)) D) D) D) (E (J 6717 D) D))) (E (J 95 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk587 : (State.search 42959 54864 31 3).Closed :=
  checkCertificate_sound cert_chunk587 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk588 : Certificate := (E (J 21 (P (P (P (P (S (State.search 42959 54864 31 3) chunk587) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 273 D) D)) (E (J 277 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 313 D) D)) D) (E (J 327 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 389 D) D)) (E (J 403 D) D)) D) D) D) D) (E (J 499 D) D)) (E (J 527 D) D)) D) D) (E (J 639 D) D)) D) (E (J 753 D) D)) D) D) D) D) D) D) (E (J 2787 D) D)) D) (E (J 27157 D) D))) (E (J 123 D) D))) D) D) (E (J 1955 D) D))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 313 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P D (E (J 319 D) D)) D) D) (E (J 799 D) D)) D)) D)) (E (J 51 (P (P (P (P D (E (J 493 D) D)) D) D) (E (J 6991 D) D))) D)) D) (E (J 59 (P D (E (J 252659 D) D))) D)) D) D) (E (J 87 D) D)) (E (J 109 D) D)) D) D) (E (J 2679 D) D))) (E (J 21 (P D (E (J 2731 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk588 : (State.power 119 144 19 2 3).Closed :=
  checkCertificate_sound cert_chunk588 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk589 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P D (E (P D (E D D)) D)) D) D))) D) D) (S (State.power 119 144 31 1 3) chunk569)) (E (S (State.search 3451 4320 31 3) chunk570) (S (State.power 119 144 29 2 3) chunk571))) D) D) (S (State.power 119 144 23 1 3) chunk577)) D) (E (J 21 (P (P (P (P (P (P (P (P (P (P (S (State.search 2261 2880 43 3) chunk579) (S (State.power 2261 2880 41 1 2) chunk580)) D) (S (State.power 2261 2880 37 1 2) chunk581)) D) D) (S (State.power 2261 2880 31 1 2) chunk582)) (S (State.power 2261 2880 29 1 2) chunk583)) D) D) (E (J 317 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 52003 69120 409 2) chunk584) D) D) D) (E (J 1541 D) D)) D) (E (J 1603 D) D)) D) D) D) (E (J 1747 D) D)) D) D) (E (J 1879 D) D)) D) (E (J 1983 D) D)) D) D) (E (J 2165 D) D)) D) D) (E (J 2391 D) D)) D) D) D) (E (J 2795 D) D)) D) D) (E (J 3221 D) D)) D) (E (J 3595 D) D)) (E (J 3821 D) D)) D) D) D) D) (E (J 5669 D) D)) D) D) (E (J 8145 D) D)) D) D) D) D) D) D)) (E (J 751 D) (E (J 797 D) D))))) (S (State.power 119 144 19 2 3) chunk588)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk589 : (State.search 119 144 19 4).Closed :=
  checkCertificate_sound cert_chunk589 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk590 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 97 D) D)) (E (J 109 D) (E (J 117 D) D))) D) (E (P (P (P D (E (J 105 D) D)) (E (J 119 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 141 D) D)) D) (E (J 195 D) (E (J 219 D) D))) (E (J 251 D) (E (J 293 D) D))) D) (E (J 709 D) (E (J 1427 D) D)))) (E (J 35 (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) (E (J 245 D) D)) (E (J 335 D) D)) D) (E (J 2477 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk590 : (State.search 58667 73680 31 3).Closed :=
  checkCertificate_sound cert_chunk590 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk591 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) (E (J 93 D) D))) D) (E (P (P (P D (E (J 85 D) D)) (E (J 95 D) D)) D) D))) D) D) (E (P (P (P (P (P D (E (P D (E (J 71 D) D)) D)) D) (E (P (P (P (P D D) (E (J 87 D) D)) (E (J 97 D) D)) D) D)) D) D) D))) (E (S (State.search 58667 73680 31 3) chunk590) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) (E (J 111 D) D)) (E (J 125 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) (E (J 253 D) D)) (E (J 353 D) D)) D) (E (J 3811 D) D))) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk591 : (State.search 2023 2456 29 4).Closed :=
  checkCertificate_sound cert_chunk591 _ (by decide +kernel)

end OddValuation17
