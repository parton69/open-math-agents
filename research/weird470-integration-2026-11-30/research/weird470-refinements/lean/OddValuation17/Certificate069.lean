import OddValuation17.Certificate068

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk552 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 57 D) D)) D) D)) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) (E (J 87 D) D)) (E (J 95 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 155 D) D)) (E (J 187 D) D)) D) (E (J 363 D) D)) D)) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 233 D) D)) (E (J 315 D) D)) D) (E (J 1655 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk552 : (State.search 294151 368928 29 3).Closed :=
  checkCertificate_sound cert_chunk552 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk553 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P D D) D) D))) D) (E (P (S (State.search 328757 409920 23 3) chunk551) D) (E (P (P (P (P (P D (E (J 31 (P D D)) D)) D) D) (E (J 45 D) D)) D) D))) (E (P (P (P (P (P (S (State.search 294151 368928 29 3) chunk552) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 151 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 215 D) D)) D) (E (J 263 D) D)) D) D) (E (J 425 D) D)) (E (J 553 D) D)) D) D)) (E (J 59 D) D))) D) (E (J 99 (P (P (P (P (P D (E (J 1337 D) D)) (E (J 1729 D) D)) D) (E (J 4573 D) D)) (E (J 35427 D) D))) (E (J 137 D) D))) (E (P (P (P (P (P (P (P D (E (J 37 D) D)) (E (J 41 D) D)) D) D) (E (J 63 D) D)) D) (E (J 149 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk553 : (State.search 17303 20496 17 4).Closed :=
  checkCertificate_sound cert_chunk553 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk554 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 57 D) D)) D) D) D)) (E (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 99 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 155 D) D)) D) D) (E (J 753 D) D)) D)) D) D) (E (J 39 (P (P D (E (J 699 D) D)) (E (J 3127 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 33 (P (P (P (P D (E (J 189 D) D)) D) (E (J 371 D) D)) D)) D)) (E (J 35 (P (P (P D (E (J 321 D) D)) D) (E (J 1845 D) D))) D)) D) D) (E (J 53 D) D)) D) (E (J 101 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk554 : (State.search 190333 225470 17 4).Closed :=
  checkCertificate_sound cert_chunk554 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk555 : Certificate := (E (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P (P D (E D D)) D) D) (E (P D D) D))) D) (E (P (P D (E (P D D) D)) D) D))) (S (State.power 1331 1464 17 1 4) chunk550)) D) (E (P (S (State.search 17303 20496 17 4) chunk553) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 215 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 33 (P (P D (E (J 317 D) D)) D)) D)) (E (J 35 (P D (E (J 1009 D) D))) D)) D) D) (E (J 51 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) (E (J 75 D) D)) D) (E (J 225 D) D)) D)) D) (E (P D D) D)))) (E (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 37 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 43 D) D)) D) D) (E (J 55 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) D) D) (E (J 103 D) D)) (E (J 133 D) D)) D) D) D)) D) D)) D)) D) (E (P (S (State.search 190333 225470 17 4) chunk554) D) (E (P D D) D))) (E (P D (E (P (P D (E (P D (E (J 101 D) D)) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk555 : (State.power 1 1 11 3 5).Closed :=
  checkCertificate_sound cert_chunk555 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk556 : Certificate := (E (P (P (S (State.search 11 12 17 5) chunk511) D) (E (P (S (State.search 143 168 17 4) chunk524) D) (E (P (P (S (State.search 1859 2196 19 4) chunk528) (S (State.power 1859 2196 17 1 3) chunk532)) D) (E (P (S (State.search 24167 28560 17 4) chunk535) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 79 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 271 D) D)) D)) D) D) (E (J 35 (P D (E (J 9129 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (J 33 (P D D)) D)) D) D) (E (J 47 D) D)) D) (E (J 81 D) D)) D)) D) D))))) (E (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E (P D (E D D)) D)) D) D) D))) D) (E (P (P (P D D) (E (P (P (P D (E (P D (E D D)) D)) D) D) D)) D) (E (P D D) D)))) (S (State.power 121 133 17 1 4) chunk537)) D) (E (P (P (P (P (P (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (P (P (P D (E D (E D D))) D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D))) (E (P (P D D) (E (P (P (P D (E (J 39 D) D)) D) D) D)) D))) D) D) (S (State.power 1573 1862 23 1 3) chunk538)) D) (E (P (S (State.search 29887 37240 23 3) chunk540) D) (E (P (S (State.search 567853 709422 23 3) chunk541) D) (E (P (P (P D D) (E (J 43 D) D)) D) D)))) (S (State.power 1573 1862 17 1 3) chunk545)) D) (S (State.power 121 133 13 2 4) chunk549))) (S (State.power 1 1 11 3 5) chunk555)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk556 : (State.power 1 1 11 1 5).Closed :=
  checkCertificate_sound cert_chunk556 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk557 : Certificate := (E (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) (E (P D D) D)))) (E (P (P (P (P D (E D (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E D (E (J 45 D) D))) (E (J 45 D) (E (J 47 D) D))) D) (E (J 51 D) (E (J 53 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) D)) D) D) (E (P (P D D) D) D)))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) D)) D) D) (E (P (P (P D (E (J 57 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P D (E (J 55 D) D)) D) D) D)) D)))) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) (E (J 59 D) D))) D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk557 : (State.power 7 8 23 1 4).Closed :=
  checkCertificate_sound cert_chunk557 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk558 : Certificate := (P (P (P (P (P (P D (E (P D (E (J 45 D) (E (J 47 D) D))) (E (P D (E (J 47 D) D)) D))) D) (E (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 55 D) (E (J 57 D) D))) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 55 D) D))) D) D) (E (J 61 D) (E (J 63 D) D))) D) (E (J 69 D) (E (J 73 D) D))) (E (J 75 D) (E (J 79 D) D))) D) (E (J 95 D) (E (J 101 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) (E (J 83 D) D)) D) (E (J 105 D) (E (J 113 D) D))) D) D) (E (P (P (P (P D D) (E (J 105 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk558 : (State.search 3857 4800 31 3).Closed :=
  checkCertificate_sound cert_chunk558 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk559 : Certificate := (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) (E (J 47 D) D))) (E (J 49 D) (E (J 51 D) D))) D) (E (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) D))) D) D) (E (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) D)) D) D)) D) D) (E (P D D) D)))) (E (S (State.search 3857 4800 31 3) chunk558) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 83 D) D)) D) (E (J 105 D) (E (J 115 D) D))) D) D) (E (P (P (P (P D D) (E (J 119 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P (P D (E (J 83 D) D)) D) (E (J 107 D) D)) D) D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk559 : (State.search 133 160 29 4).Closed :=
  checkCertificate_sound cert_chunk559 _ (by decide +kernel)

end OddValuation17
